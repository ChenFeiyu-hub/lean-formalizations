import Reversals.WitnessL
import Reversals.WitnessT
import Reversals.WitnessR
import Reversals.Experiment
import Reversals.Trace

/-! # The opening comparison and its numerical separation

Only the three specified opponents/target are used here. Optimality among
the entire set at threshold 62 or 63 is a separate finite-table question.
-/

namespace Reversals.Examples
open Scan Experiment Alt

theorem hit211 : (56,5,0) ∈ hits 211 := by
  rw [exact_indices]
  change 2 ≤ 56 ∧ 56%2=0 ∧ 0<5 ∧ 5%2=1 ∧ 3*(62+2)<211 ∧
    score 211 ⟨62,62,87⟩ < score 211 ⟨56,61,94⟩ ∧
    score 211 ⟨56,61,94⟩ < score 211 ⟨64,64,83⟩
  rw [exact211L,exact211T,exact211R]
  decide +kernel

theorem mark211 :
    let l := score 211 ⟨62,62,87⟩
    let t := score 211 ⟨56,61,94⟩
    let r := score 211 ⟨64,64,83⟩
    2067186589*(r-l) < 10^10*(t-l) ∧ 10^10*(t-l) < 2067186590*(r-l) := by
  simp only [exact211L,exact211T,exact211R]
  decide +kernel

/-- The normalization is 2 times 211 factorial. A report alone separates
this pair at absolute error 2^(-187), but not at 2^(-186). -/
theorem precision211 :
    let gap := score 211 ⟨64,64,83⟩ - score 211 ⟨62,62,87⟩
    let denom := 2 * Nat.factorial 211
    19457 * denom < 10^60 * gap ∧ 10^60 * gap < 19458 * denom ∧
      2^185 * gap < denom ∧ denom < 2^186 * gap := by
  simp only [exact211L,exact211R]
  decide +kernel

theorem least211 {g h : G 211}
    (hg : shape g = Scan.partition (by decide : Admissible 211 0 2 ⟨62,62,87⟩))
    (hh : shape h = Scan.partition (by decide : Admissible 211 0 2 ⟨64,64,83⟩)) :
    IsLeast {d : ℤ | ∃ x : CycleType 211, irrep x g ≠ irrep x h ∧
       d = ((natural 211).dim x:ℤ)} (ShapesData.D 211 62) := by
  have hs (t : Triple) (ht : Admissible 211 0 2 t) (x : G 211)
      (hx : shape x = Scan.partition ht) : Equiv.Perm.sign x = 1 := by
    rw [sign_pos_iff,fee,hx,triple_fee]
  have hd : Detect.First (shape g) (shape h) 62 := by
    rw [hg,hh]
    exact first_difference _ _ (by decide)
  exact Trace.least (by decide) (by decide) ((hs _ _ g hg).trans (hs _ _ h hh).symm) hd

end Reversals.Examples
