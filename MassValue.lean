module
public import FlagCount
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem exact_count : hitCount 5 0 3 4 0 0 = 363917824 := by decide +kernel
theorem exact_den : den 5 0 = 1073741824 := by decide +kernel
#print axioms exact_count

end
end C4aCapSet.Flag
