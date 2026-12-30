import Tests.Along
import Tests.Arm.New
import LeanLean.Programs.Pool.Arm

/-! The functions from `Tests/Along.lean` as Arm machine code. -/

namespace Tests.Values

compile_def Mixed.sum for arm
compile_def Mixed.bits for arm
compile_def Mixed.pick for arm
compile_def Mixed.heavy for arm
compile_def roomOr for arm
compile_def firstRoom for arm
compile_def firstWeight for arm
compile_def secondBits for arm

end Tests.Values

namespace Tests.Making

compile_def Reading.next for arm
compile_def Reading.moved for arm
compile_def Reading.weighed for arm
compile_def Reading.apart for arm
compile_def reading for arm
compile_def noReading for arm
compile_def places for arm
compile_def lastPlace for arm
compile_def lastValue for arm

end Tests.Making
