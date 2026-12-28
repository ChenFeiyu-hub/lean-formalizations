import Reversals.Halves

/-! # Joint frequencies from bounded events

One can obtain the joint probabilities without moment estimates. In
particular a high-order binomial weight need not be controlled on the
exceptional set if the only objective is a point probability. -/

noncomputable section
namespace Reversals.Grid
open Filter Topology Experiment Phase Finset
open scoped Classical

variable {X P : ℕ → ℕ} {B y c : ℝ} {v : ℕ → ℝ}

def boundedWeight (X : ℕ → ℕ) (v : ℕ → ℝ) (N n : ℕ) := atom (X N) * v n

theorem bounded_tail (h : Track X P y) (he : Rare X B)
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (hw : LocalLaw X P (boundedWeight X v) y c) (j : ℕ) :
    Tendsto (fun N => select (X N) (boundedWeight X v N) (fun n => j ≤ boundary B n))
      atTop (𝓝 (mixedTail y j * c)) := by
  have hp (N n : ℕ) : 0 ≤ boundedWeight X v N n := mul_nonneg (atom_nonneg _) (hv n).1
  apply Trials.transport (ideal_limit h hp hw j) (he j)
  intro N
  unfold select
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  have hh : boundedWeight X v N n ≤ atom (X N) :=
    mul_le_of_le_one_right (atom_nonneg _) (hv n).2
  by_cases ha : j ≤ boundary B n <;> by_cases hi : Ideal j n <;>
    simp [Mistake,ha,hi,abs_of_nonneg (hp N n),hh]

/-- Subtract the two consecutive tails. This works with any observable in
the unit interval, including overlapping events when tested separately. -/
theorem bounded_joint (h : Track X P y) (he : Rare X B)
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (hw : LocalLaw X P (boundedWeight X v) y c) (j : ℕ) :
    Tendsto (fun N => select (X N) (boundedWeight X v N) (fun n => boundary B n = j))
      atTop (𝓝 (weight y j * c)) := by
  rw [weight,sub_mul]
  apply ((bounded_tail h he hv hw j).sub (bounded_tail h he hv hw (j+1))).congr'
  refine Eventually.of_forall fun N => ?_
  simp only [select,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> first | rfl | omega | ring

def indicator (E : ℕ → Prop) (n : ℕ) : ℝ := if E n then 1 else 0

theorem event (h : Track X P y) (he : Rare X B) (E : ℕ → Prop)
    (hw : ∀ r, Residue r → SmallBlocks (discrepancy (indicator E) c r)) (j : ℕ) :
    Tendsto (fun N => select (X N) (fun _ => atom (X N))
      (fun n => boundary B n = j ∧ E n)) atTop (𝓝 (weight y j * c)) := by
  have hv (n : ℕ) : 0 ≤ indicator E n ∧ indicator E n ≤ 1 := by
    unfold indicator
    split <;> norm_num
  apply (bounded_joint h he hv (prefixes h hw) j).congr'
  refine Eventually.of_forall fun N => sum_congr rfl fun n _ => ?_
  by_cases ha : boundary B n = j <;> by_cases hn : E n <;>
    simp [boundedWeight,indicator,ha,hn]

end Reversals.Grid
end
