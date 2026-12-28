import Reversals.Base.Dimensions
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-! # Character degrees in row notation -/

set_option autoImplicit false

noncomputable section
namespace Reversals.Cycles
open Young Alt Detect ShapesData.Shapes Equiv.Perm
variable {n : ℕ}

theorem list_dim (x : CycleType n) : degree (rows x) = ((natural n).dim x : ℤ) := by
  rw [degree_eq (valid x),partition_rows]

end Reversals.Cycles
end
