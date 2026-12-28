import Reversals.Correspondence
import Reversals.Subsequences

/-! # The distribution of the full lower-threshold experiment

The parity exclusions and extremal estimates need only hold eventually
at odd degrees. A finite number of exceptional degrees gives a uniform
bound over all events of the count, including incidence. -/

noncomputable section
namespace Reversals.Crossings
open Finset Experiment Poisson Filter Topology

def scanned (n : ℕ) := (targets n).card
def EventuallyValid : Prop := ∀ᶠ n in atTop, n%2 = 1 → Bounds n

def hist (x t : ℕ) := ∑ n ∈ odds x, atom x * point t (scanned n)
def anyExit (x : ℕ) := ∑ n ∈ odds x, if 0 < scanned n then atom x else 0

theorem agreement (h : EventuallyValid) :
    ∃ M, ∀ n ≥ M, n%2 = 1 → scanned n = count n := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  exact ⟨M,fun n hn ho => (counts (hM n hn ho)).symm⟩

/-- A bound simultaneously for all indicator functions, at the same cutoff. -/
theorem uniform (h : EventuallyValid) :
    ∃ M : ℕ, ∀ x : ℕ, ∀ f : ℕ → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 1) →
      |(∑ n ∈ odds x, atom x * f (scanned n)) -
       (∑ n ∈ odds x, atom x * f (count n))| ≤ M * atom x := by
  obtain ⟨M,hM⟩ := agreement h
  refine ⟨M,fun x f hf => ?_⟩
  rw [← sum_sub_distrib]
  have hh := atom_nonneg x
  calc
    _ ≤ ∑ n ∈ odds x, |atom x * f (scanned n) - atom x * f (count n)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ odds x, if n < M then atom x else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases hm : n < M
      · rw [if_pos hm,← mul_sub,abs_mul,abs_of_nonneg hh]
        apply mul_le_of_le_one_right hh
        rw [abs_le]
        constructor <;> linarith [(hf (scanned n)).1,(hf (scanned n)).2,
          (hf (count n)).1,(hf (count n)).2]
      simp [hm,hM n (le_of_not_gt hm) (mem_filter.mp hn).2]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hh
      have hsub : (odds x).filter (fun n => n < M) ⊆ range M :=
        fun _ hn => mem_range.mpr (mem_filter.mp hn).2
      exact_mod_cast (card_le_card hsub).trans_eq (card_range M)

theorem negligible {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) (M : ℕ) :
    Tendsto (fun N => (M:ℝ)*atom (X N)) atTop (𝓝 0) := by
  have hc : Tendsto (fun N => (odds (X N)).card) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [tendsto_atTop.mp hx (2*b)] with N hN
    rw [Grid.odd_card]
    omega
  simpa only [atom,one_div,mul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hc)).const_mul (M:ℝ)

theorem same_event (h : EventuallyValid) (z : ℝ) :
    Grid.Accumulates anyExit z ↔ Grid.Accumulates frequency z := by
  obtain ⟨M,hM⟩ := uniform h
  have ht (x : ℕ) : |anyExit x-frequency x| ≤ M*atom x := by
    simpa [anyExit,frequency,mul_ite] using
      hM x (fun k => if 0 < k then 1 else 0) (fun k => by by_cases hk : 0 < k <;> simp [hk])
  constructor
  · rintro ⟨X,hx,hz⟩
    exact ⟨X,hx,Trials.transport hz (negligible hx M)
      (fun N => (abs_sub_comm _ _).trans_le (ht (X N)))⟩
  · rintro ⟨X,hx,hz⟩
    exact ⟨X,hx,Trials.transport hz (negligible hx M) (fun N => ht (X N))⟩

theorem interval {B : ℝ} (h : EventuallyValid) (he : Grid.Estimates B Intensity.total) (z : ℝ) :
    Grid.Accumulates anyExit z ↔
      Phase.incidence 1 Intensity.total ≤ z ∧ z ≤ Phase.incidence (16/15) Intensity.total :=
  (same_event h z).trans (Grid.incidence_interval he z)

theorem hist_sum {x : ℕ} (hx : 1 ≤ x) : HasSum (hist x) 1 := by
  exact (empirical_sum hx scanned).congr_fun fun t => by simp [hist,point,eq_comm]

theorem limit {X P : ℕ → ℕ} {y B : ℝ} (h : EventuallyValid) (ht : Grid.Track X P y)
    (hm : Grid.BulkMoments X P B y Intensity.total) (he : Grid.Rare X B) :
    Tendsto (fun N => ∑' t, |hist (X N) t - limitMass y Intensity.total t|)
      atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := uniform h
  have hp (x t : ℕ) : 0 ≤ hist x t :=
    sum_nonneg fun _ _ => mul_nonneg (atom_nonneg _) (point_nonneg _ _)
  have sq := limit_sum ht.bounds.1 ht.bounds.2 Intensity.total
  have hq := limit_nonneg ht.bounds.1 ht.bounds.2 Intensity.total_pos.le
  have hl (t : ℕ) : Tendsto (fun N => hist (X N) t) atTop (𝓝 (limitMass y Intensity.total t)) := by
    apply Trials.transport (count_limit (Grid.derive ht hm he) t) (negligible ht.grows M)
    exact fun N => hM (X N) (point t) (fun k => by unfold point; split <;> norm_num)
  exact discrete_limit (fun N => hp (X N))
    ((tendsto_atTop.mp ht.grows 1).mono fun _ hn => hist_sum hn) hq sq hl

end Reversals.Crossings
end
