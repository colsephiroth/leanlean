import Tests.Along
import Tests.X86.New
import LeanLean.Programs.Pool.Code

/-! The functions from `Tests/Along.lean` as x86-64 machine code. -/

namespace Tests.Values

compile_def Mixed.sum
compile_def Mixed.bits
compile_def Mixed.pick
compile_def Mixed.heavy
compile_def roomOr
compile_def firstRoom
compile_def firstWeight
compile_def secondBits

end Tests.Values

namespace Tests.Making

compile_def Reading.next
compile_def Reading.moved
compile_def Reading.weighed
compile_def Reading.apart
compile_def reading
compile_def noReading
compile_def places
compile_def lastPlace
compile_def lastValue

end Tests.Making
