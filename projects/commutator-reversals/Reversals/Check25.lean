import Reversals.Fast

/-! # Direct evaluation in degree 25

The two constants below are computed again by reduction in the kernel.
This check uses neither a verified-input assumption nor the sample tables.
-/

namespace Reversals.Examples
open Scan Fast
set_option maxRecDepth 4000
set_option maxHeartbeats 20000000

theorem exact25L : score 25 ⟨6,6,13⟩ = 29829256108982891974213632 := by
  apply Nat.cast_injective (R:=ℤ)
  rw [evaluate 6 6 13 (by decide : Admissible 25 0 2 ⟨6,6,13⟩)]
  decide +kernel

theorem exact25R : score 25 ⟨8,8,9⟩ = 29829254823291429159174144 := by
  apply Nat.cast_injective (R:=ℤ)
  rw [evaluate 8 8 9 (by decide : Admissible 25 0 2 ⟨8,8,9⟩)]
  decide +kernel

theorem actual25 : score 25 ⟨6,6,13⟩ - score 25 ⟨8,8,9⟩ = 1285691462815039488 := by
  rw [exact25L,exact25R]

end Reversals.Examples
