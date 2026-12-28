import Reversals.Bounded

/-! # Finite cell probabilities

On every half interval within each residue, mixed binomial moments
suffice. They concern only the vector of interior cell counts. No
factorization involving the boundary is imposed. -/

noncomputable section
namespace Reversals.Cells
open Grid Filter Topology Experiment Poisson Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {V : ℕ → ι → ℕ} {a : ι → ℝ}
    {X P : ℕ → ℕ} {y B : ℝ}

def Blocks (V : ℕ → ι → ℕ) (a : ι → ℝ) : Prop :=
  ∀ (k : ι → ℕ) (r : ℕ), Residue r → SmallBlocks
    (discrepancy (fun n => ∏ i, basis (k i) (V n i)) (∏ i, term (a i) (k i)) r)

/-- First use the sieve only on ordinary prefixes. -/
theorem points (h : Track X P y) (hc : Blocks V a) (t : ι → ℕ) :
    LocalLaw X P (boundedWeight X (indicator (fun n => V n = t))) y
      (∏ i, mass (a i) (t i)) := by
  classical
  intro r hr z hz
  let S := fun N => odds (X N)
  let W := fun N n => if n%6 = r ∧ (n:ℝ)/(P N) ≤ z then atom (X N) else 0
  have hw (N) (n : ℕ) (_ : n ∈ S N) : 0 ≤ W N n := by
    unfold W
    split
    · exact atom_nonneg _
    exact le_rfl
  have hm : Moments S W (fun _ n => V n) a (share y z) := by
    intro k
    rw [mul_comm]
    apply (prefixes h (hc k) r hr z hz).congr'
    refine Eventually.of_forall fun N => sum_congr rfl fun n _ => ?_
    simp only [W,ite_mul,zero_mul]
  rw [mul_comm]
  apply (Poisson.joint _ _ _ _ _ hw hm t).congr'
  refine Eventually.of_forall fun N => sum_congr rfl fun n _ => ?_
  simp only [W,boundedWeight,indicator]
  split_ifs <;> simp

theorem joint (h : Track X P y) (hc : Blocks V a) (he : Rare X B)
    (j : ℕ) (t : ι → ℕ) :
    Tendsto (fun N => Grid.select (X N) (fun _ => atom (X N))
      (fun n => boundary B n = j ∧ V n = t)) atTop
      (𝓝 (Phase.weight y j * ∏ i, mass (a i) (t i))) := by
  have hp (n : ℕ) : 0 ≤ indicator (fun n => V n = t) n ∧
      indicator (fun n => V n = t) n ≤ 1 := by
    unfold indicator
    split <;> norm_num
  apply (bounded_joint h he hp (points h hc t) j).congr'
  refine Eventually.of_forall fun N => sum_congr rfl fun n _ => ?_
  by_cases ha : boundary B n = j <;> by_cases hn : V n = t <;>
    simp [boundedWeight,indicator,ha,hn]

end Reversals.Cells
end
