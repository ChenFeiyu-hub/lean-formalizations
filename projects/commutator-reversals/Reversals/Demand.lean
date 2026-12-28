import Reversals.Adjacent
import Reversals.Check211

/-! # Observation costs in degree 211 -/

namespace Reversals.Examples
open Cutoff Experiment

theorem hit_cost {n i d k : ℕ} (h : (i,d,k) ∈ hits n) :
    Needs n (Cutoff.length i d k) := hit_needs ((exact_indices n i d k).mp h)

set_option maxRecDepth 12000 in
theorem needed211 : Needs 211 62 := by
  have h := hit_cost (n := 211) (i := 56) (d := 5) (k := 0) hit211
  rw [show Cutoff.length 56 5 0 = 62 by decide] at h
  exact h

theorem length211 : 62 ≤ J 211 := needed211.le

set_option maxRecDepth 4000 in
theorem cost211 : dimension 211 62 =
    1092843459833371724539982164889513746991410108660360512 := by
  rw [dimension,if_neg (by decide),Nat.choose_eq_factorial_div_factorial (by decide : 62 ≤ 211),
    Nat.choose_eq_factorial_div_factorial (by decide : 62-1 ≤ 211)]
  decide +kernel

/-- The opening strict comparison suffices for both lower bounds. -/
theorem at_least211 : 1092843459833371724539982164889513746991410108660360512 ≤
    dimension 211 (J 211) := by
  rw [← cost211]
  have h := bound 211
  exact increasing (by decide) length211 (by omega)

/-- The upper bounds use the additional exhaustive adjacent scan. -/
theorem budgets211 (h : Runtime.checkChanges (Runtime.input 211) = true) :
    IsLeast {q : ℕ | Solves 211 (prefixView 211 q)} 62 ∧
    IsLeast {b : ℤ | 1 ≤ b ∧ Solves 211 (traceView 211 b)}
      1092843459833371724539982164889513746991410108660360512 := by
  have hj := Runtime.cutoff211 h
  have h₁ := least 211
  have h₂ := least_dim (by decide : 211%2=1)
  rw [hj] at h₁ h₂
  rw [cost211] at h₂
  exact ⟨h₁,h₂⟩

end Reversals.Examples
