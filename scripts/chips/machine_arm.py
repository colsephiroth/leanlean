"""An Arm chip for `steps_arm.py` and `compare_arm.py`: the one of this very computer, or the emulator QEMU. Both load a program that's nothing but pages of code and memory. Then somebody outside sets the registers, lets it run,
and looks at everything again."""
import atexit
import ctypes
import os
import platform
import re
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time

from before import computer, tool

PAGE = 0x1000
# Where the emulator puts address 0 in its own memory.
BASE = 0x100000000000
# The program needs Linux to have pages of the usual size. Some Arm computers have bigger ones, and get the emulator.
REAL = platform.system() == "Linux" and platform.machine() == "aarch64" and os.sysconf("SC_PAGE_SIZE") == PAGE


def program(begins, parts):
    """An Arm program in Linux's format, with nothing in it but these pages: where each part goes, what may be done with it (6 is reading and writing, and 5 is reading and running), and what's in there."""
    out = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1, begins, 64, 0, 0, 64, 56, len(parts), 0, 0, 0)
    at = PAGE
    for address, may, data in parts:
        out += struct.pack("<IIQQQQQQ", 1, may, at, address, address, len(data), len(data), PAGE)
        at += len(data)
    return out.ljust(PAGE, b"\0") + b"".join(data for _, _, data in parts)


class Emulator:
    """QEMU, driven the way a debugger does it. Its memory is read and written from outside, through Linux."""
    it, on = "the emulator", "in the emulator"

    def __init__(self, program, place, there, touches):
        self.dir = tempfile.TemporaryDirectory()
        path = self.dir.name + "/program"
        with open(path, "wb") as f:
            f.write(program)
        os.chmod(path, 0o700)
        self.qemu = subprocess.Popen(["qemu-aarch64", "-B", hex(BASE), "-g", self.dir.name + "/socket", path])
        atexit.register(self.qemu.kill)
        self.socket = socket.socket(socket.AF_UNIX)
        self.socket.settimeout(20)
        for _ in range(200):
            try:
                self.socket.connect(self.dir.name + "/socket")
                break
            except OSError:
                if self.qemu.poll() is not None:
                    sys.exit("The emulator didn't start.")
                time.sleep(0.05)
        self.input = self.socket.makefile("rb")
        self.memory = os.open(f"/proc/{self.qemu.pid}/mem", os.O_RDWR)
        if self.ask(f"m{place:x},40") != self.read(place, 64).hex() or self.read(place, 64) != there[:64]:
            sys.exit("The emulator's memory isn't where it should be.")

    def ask(self, text):
        self.socket.sendall(b"$%s#%02x" % (text.encode(), sum(text.encode()) % 256))
        while self.input.read(1) != b"$":
            pass
        answer = b""
        while (c := self.input.read(1)) != b"#":
            answer += c
        self.input.read(2)
        self.socket.sendall(b"+")
        return answer.decode()

    def ok(self, text):
        if self.ask(text) != "OK":
            sys.exit(f"The emulator didn't take {text[:20]}.")

    def write(self, address, data):
        os.pwrite(self.memory, data, BASE + address)

    def read(self, address, size):
        return os.pread(self.memory, size, BASE + address)

    def set(self, x, sp, pc, flags):
        self.ok("G" + struct.pack("<33QI", *x, sp, pc, flags).hex())

    def stop_at(self, address):
        self.ok(f"Z0,{address:x},4")

    def get(self):
        *x, sp, pc, flags = struct.unpack("<33QI", bytes.fromhex(self.ask("g"))[:268])
        return x, sp, pc, flags

    def go(self, how, name=None):
        """`s` is one instruction, and `c` goes on until it stops. Anything that goes wrong, like storing where there's no memory, comes back as a signal other than 5."""
        return self.ask(how)[1:3] == "05"


class Chip:
    """The chip of this computer. It runs the same program, and Linux lets us stop it, set all of its registers and look at everything again."""
    it, on = "the chip", "on this chip"

    def __init__(self, program, place, there, touches):
        self.touches = touches
        self.libc = ctypes.CDLL(None, use_errno=True)
        self.libc.ptrace.restype = ctypes.c_long
        self.libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
        with tempfile.TemporaryDirectory() as dir_:
            path = dir_ + "/program"
            with open(path, "wb") as f:
                f.write(program)
            os.chmod(path, 0o700)
            self.pid = os.fork()
            if self.pid == 0:
                try:
                    self.ptrace(0)  # Let the other process control this one, from the first instruction of the program on.
                    os.execv(path, [path])
                finally:
                    os._exit(1)
            if not self.stopped():
                sys.exit("The test program didn't start.")
        atexit.register(os.kill, self.pid, signal.SIGKILL)
        self.memory = os.open(f"/proc/{self.pid}/mem", os.O_RDWR)
        self.rest, (*_, self.state) = self.registers(2, 528), struct.unpack("<34Q", self.registers(1, 272))
        if self.read(place, len(there)) != there:
            sys.exit("The test program's memory isn't where it should be.")

    def ptrace(self, what, which=None, data=None):
        if self.libc.ptrace(what, getattr(self, "pid", 0), which, data) != 0:
            sys.exit("The test program can't be controlled: " + os.strerror(ctypes.get_errno()))

    def stopped(self):
        """Wait until it stops, and say if that's because of a step or a `brk`, and nothing went wrong."""
        status = os.waitpid(self.pid, 0)[1]
        if not os.WIFSTOPPED(status):
            sys.exit("The test program is gone.")
        self.signal = os.WSTOPSIG(status)
        return self.signal == signal.SIGTRAP

    def registers(self, which, size, new=None):
        """Linux's set 1 has the normal registers, and set 2 has everything about floating point."""
        data = ctypes.create_string_buffer(new, size) if new else ctypes.create_string_buffer(size)
        where = (ctypes.c_uint64 * 2)(ctypes.addressof(data), size)
        self.ptrace(0x4205 if new else 0x4204, which, where)
        if where[1] != size:
            sys.exit("Linux has other registers than this script knows.")
        return data.raw

    def write(self, address, data):
        os.pwrite(self.memory, data, address)

    def read(self, address, size):
        return os.pread(self.memory, size, address)

    def set(self, x, sp, pc, flags):
        self.registers(1, 272, struct.pack("<34Q", *x, sp, pc, self.state & ~(15 << 28) | flags))

    def stop_at(self, address):
        self.write(address, 0xd4200000.to_bytes(4, "little"))  # brk #0

    def get(self):
        *x, sp, pc, flags = struct.unpack("<34Q", self.registers(1, 272))
        return x, sp, pc, flags

    def go(self, how, name=None):
        """The same two ways as in the emulator. None of our instructions should change anything about floating point. C may: every register but the lower halves of the ones from 8 to 15, and the notes about what
        happened in a calculation, which come right behind the 32 registers. It has to leave the setting behind those alone."""
        self.ptrace(9 if how == "s" else 7)
        fine = self.stopped()
        now = self.registers(2, 528)
        if now != self.rest:
            own = [*(range(16 * r, 16 * r + 8) for r in range(8, 16)), range(516, 520)]
            if name not in self.touches or any(now[r.start:r.stop] != self.rest[r.start:r.stop] for r in own):
                sys.exit("Something about floating point changed.")
            self.registers(2, 528, self.rest)
        return fine

    def name(self):
        said = dict(re.findall(r"^(.+?): +(.+)$", subprocess.run(["lscpu"], capture_output=True, text=True, env={**os.environ, "LC_ALL": "C"}).stdout, re.M))
        return f"{said.get('Vendor ID', 'unknown')} {said.get('Model name', 'unknown')}"


def machine(begins, parts, place, touches=()):
    """Starts there, with these parts, and looks if the one at `place` is where it should be. `touches` has the functions that may change something about numbers with a point."""
    there = next(data for where, _, data in parts if where == place)
    return (Chip if REAL else Emulator)(program(begins, parts), place, there, touches)


def which():
    """What the chip is, for `before.py`."""
    return computer() if REAL else tool("qemu-aarch64")
