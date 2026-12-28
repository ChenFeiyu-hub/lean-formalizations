import Reversals.Experiment
import Reversals.Mesh
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Total variation for the odd-degree count law

The input consists of boundary-weighted moments, as in Experiment.Input.
The proof uses only convergence on each atom and exact normalization.
-/

noncomputable section
namespace Reversals.Experiment
open Finset Filter Topology Poisson

variable {X : ℕ → ℕ} {x : ℕ} {y a B : ℝ}

def limitMass (y a : ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ range (t+1), Phase.weight y j * mass a (t-j)

theorem limit_nonneg (hy : 1 ≤ y) (hy' : y ≤ 4) (ha : 0 ≤ a) (t : ℕ) :
    0 ≤ limitMass y a t :=
  sum_nonneg fun j _ => mul_nonneg (Phase.weight_nonneg hy hy' j) (mass_nonneg ha (t-j))

theorem limit_sum (hy : 1 ≤ y) (hy' : y ≤ 4) (a : ℝ) :
    HasSum (limitMass y a) 1 := by
  have h := Phase.normalization hy hy'
  have g := mass_sum a
  simpa only [h.tsum_eq,g.tsum_eq,one_mul,limitMass] using
    hasSum_sum_range_mul_of_summable_norm h.summable.norm g.summable.norm

theorem histogram_nonneg (x t : ℕ) : 0 ≤ histogram x t :=
  sum_nonneg fun _ _ => mul_nonneg (atom_nonneg x) (point_nonneg _ _)

theorem empirical_sum {α : Type*} [DecidableEq α] (hx : 1 ≤ x) (v : ℕ → α) :
    HasSum (fun t => ∑ n ∈ odds x, if t = v n then atom x else 0) 1 := by
  rw [← normalized hx]
  exact hasSum_sum fun n _ => hasSum_ite_eq (v n) (atom x)

theorem histogram_sum (hx : 1 ≤ x) : HasSum (histogram x) 1 := by
  exact (empirical_sum hx count).congr_fun fun t => by simp [histogram,point,eq_comm]

theorem overlap {α : Type*} (p q : α → ℝ) (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (sp : HasSum p 1) (sq : HasSum q 1) :
    (∑' t, |p t-q t|) = 2 - 2 * ∑' t, min (p t) (q t) := by
  have sm : Summable fun t => min (p t) (q t) :=
    .of_nonneg_of_le (fun t => le_min (hp t) (hq t)) (fun _ => min_le_right _ _) sq.summable
  have hr := (sp.add sq).sub (sm.hasSum.mul_left 2)
  have he : (fun t => |p t-q t|) = (fun t => p t + q t - 2 * min (p t) (q t)) := by
    funext t
    rcases le_total (p t) (q t) with ht|ht
    · rw [abs_of_nonpos (sub_nonpos.mpr ht), min_eq_left ht]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr ht), min_eq_right ht]
      ring
  rw [he,hr.tsum_eq]
  norm_num

theorem discrete_limit {α : Type*} {p : ℕ → α → ℝ} {q : α → ℝ}
    (hp : ∀ N t, 0 ≤ p N t) (sp : ∀ᶠ N in atTop, HasSum (p N) 1)
    (hq : ∀ t, 0 ≤ q t) (sq : HasSum q 1)
    (h : ∀ t, Tendsto (fun N => p N t) atTop (𝓝 (q t))) :
    Tendsto (fun N => ∑' t, |p N t - q t|) atTop (𝓝 0) := by
  have hm : Tendsto (fun N => ∑' t, min (p N t) (q t)) atTop (𝓝 (∑' t, q t)) := by
    apply tendsto_tsum_of_dominated_convergence sq.summable
    · intro t
      simpa only [min_self] using (h t).min (tendsto_const_nhds (x := q t))
    · exact Eventually.of_forall fun N t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp _ _) (hq t))]
        exact min_le_right _ _
  rw [sq.tsum_eq] at hm
  have hl := (hm.const_mul 2).const_sub 2
  norm_num at hl
  apply hl.congr'
  filter_upwards [sp] with N hn
  exact (overlap _ _ (hp N) hq hn sq).symm

/-- Twice the total variation of the count histograms tends to zero. -/
theorem total_variation (hx : Tendsto X atTop atTop) (hy : 1 ≤ y) (hy' : y ≤ 4)
    (ha : 0 ≤ a) (h : Input X B y a) :
    Tendsto (fun N => ∑' t, |histogram (X N) t - limitMass y a t|) atTop (𝓝 0) :=
  discrete_limit (fun N => histogram_nonneg (X N))
    ((tendsto_atTop.mp hx 1).mono fun _ hn => histogram_sum hn)
    (limit_nonneg hy hy' ha) (limit_sum hy hy' a) (count_limit h)

theorem count_law (hx : Tendsto X atTop atTop) (hy : 1 ≤ y) (hy' : y ≤ 4)
    (h : Input X B y Intensity.total) :
    Tendsto (fun N => ∑' t, |histogram (X N) t - limitMass y Intensity.total t|)
      atTop (𝓝 0) :=
  total_variation hx hy hy' Intensity.total_pos.le h

end Reversals.Experiment
end
