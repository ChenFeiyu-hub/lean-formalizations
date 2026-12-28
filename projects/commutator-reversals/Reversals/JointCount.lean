import Reversals.Dual

/-! # Joint total variation on the two counts -/

noncomputable section
namespace Reversals.Grid
open Filter Topology Experiment Poisson Finset

def pairLaw (y a : ℝ) (t : ℕ × ℕ) := limitMass y a t.1 * mass a t.2

theorem pair_sum (y a : ℝ) (hy : 1 ≤ y) (hy' : y ≤ 4) :
    HasSum (pairLaw y a) 1 := by
  have hf := limit_sum hy hy' a
  have hg := mass_sum a
  simpa only [pairLaw,one_mul] using
    hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem pair_normalized {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun t : ℕ × ℕ => pairFreq m t.1 t.2) 1 := by
  have ht := empirical_sum hm (fun n => (count n,upperCount n))
  refine ht.congr_fun ?_
  intro t
  rcases t with ⟨k,u⟩
  unfold pairFreq select
  apply sum_congr rfl
  intro n _
  simp only [Prod.mk.injEq,eq_comm]

theorem pair_tv {X P : ℕ → ℕ} {B y : ℝ}
    (h : Track X P y) (hd : DualBlocks B Intensity.total) :
    Tendsto (fun N => ∑' t : ℕ × ℕ,
      |pairFreq (X N) t.1 t.2 - pairLaw y Intensity.total t|) atTop (𝓝 0) := by
  refine discrete_limit (α := ℕ × ℕ) (p := fun N t => pairFreq (X N) t.1 t.2)
    (q := pairLaw y Intensity.total) ?_ ?_ ?_ (pair_sum y _ h.bounds.1 h.bounds.2) ?_
  · intro N t
    unfold pairFreq select
    apply sum_nonneg
    intro n _
    split
    · exact atom_nonneg _
    · exact le_rfl
  · filter_upwards [tendsto_atTop.mp h.grows 1] with N hn
    exact pair_normalized hn
  · intro t
    unfold pairLaw
    exact mul_nonneg (limit_nonneg h.bounds.1 h.bounds.2 Intensity.total_pos.le _)
      (mass_nonneg Intensity.total_pos.le _)
  · intro t
    exact two_counts h hd t.1 t.2

end Reversals.Grid
end
