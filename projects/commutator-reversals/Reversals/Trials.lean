import Reversals.Joint

/-! # One categorical trial for each allowed gap

The inactive outcome includes all marks outside the selected cells. The
active outcomes can be arbitrary disjoint cells, on either side of zero.
The factorization premise tests a gap only against counts from other gaps.
There is no Poisson premise. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Trials
open Finset

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

structure Scheme (Ω ι : Type*) where
  gaps : Finset ℕ
  sample : Finset Ω
  w : Ω → ℝ
  mark : ℕ → Ω → Option ι
  p : ℕ → ι → ℝ

namespace Scheme

variable (M : Scheme Ω ι)

def b (d : ℕ) := ∑ i, M.p d i
def mean (i : ι) := ∑ d ∈ M.gaps, M.p d i
def cost := ∑ d ∈ M.gaps, M.b d ^ 2
def counts (D : Finset ℕ) (u : Ω) (i : ι) :=
  ∑ d ∈ D, if M.mark d u = some i then 1 else 0
def prob (D : Finset ℕ) (t : ι → ℕ) :=
  ∑ u ∈ M.sample, if M.counts D u = t then M.w u else 0
def rate (d : ℕ) : Option ι → ℝ
  | none => 1-M.b d
  | some i => M.p d i

/-- A finite sample model, with the single-gap factorization needed below. -/
structure Independent : Prop where
  nonneg : ∀ u ∈ M.sample, 0 ≤ M.w u
  total : ∑ u ∈ M.sample, M.w u = 1
  positive : ∀ d ∈ M.gaps, ∀ i, 0 ≤ M.p d i
  bounded : ∀ d ∈ M.gaps, M.b d ≤ 1
  split : ∀ d ∈ M.gaps, ∀ D ⊆ M.gaps, d ∉ D → ∀ a t,
    (∑ u ∈ M.sample, if M.mark d u = a ∧ M.counts D u = t then M.w u else 0) =
       M.rate d a * M.prob D t

omit [Fintype ι] in
theorem empty_counts (u : Ω) : M.counts ∅ u = 0 := by
  funext i
  simp [counts]

theorem empty_prob (hm : M.Independent) : M.prob ∅ 0 = 1 := by
  simpa [prob,empty_counts] using hm.total

omit [Fintype ι] in
theorem step {D : Finset ℕ} {d : ℕ} (hd : d ∉ D) (u : Ω) (i : ι) :
    M.counts (insert d D) u i =
      (if M.mark d u = some i then 1 else 0) + M.counts D u i := by
  simp only [counts,sum_insert hd]

omit [Fintype ι] in
theorem no_mark {D : Finset ℕ} {d : ℕ} (hd : d ∉ D) {u : Ω}
    (hm : M.mark d u = none) : M.counts (insert d D) u = M.counts D u := by
  funext i
  simp [M.step hd,hm]

omit [Fintype ι] in
theorem no_hits {D : Finset ℕ} {d : ℕ} (hd : d ∉ D) (u : Ω) :
    M.counts (insert d D) u = 0 ↔ M.mark d u = none ∧ M.counts D u = 0 := by
  cases he : M.mark d u with
  | none => simp [M.no_mark hd he]
  | some i =>
    have hn : M.counts (insert d D) u ≠ 0 := by
      intro h
      have := congrFun h i
      simp [M.step hd,he] at this
    simp [hn]

theorem void (hm : M.Independent) (D : Finset ℕ) (hs : D ⊆ M.gaps) :
    M.prob D 0 = ∏ d ∈ D, (1-M.b d) := by
  induction D using Finset.induction_on with
  | empty => rw [M.empty_prob hm,prod_empty]
  | @insert d D hd ih =>
    obtain ⟨hdm,hD⟩ := insert_subset_iff.mp hs
    rw [prod_insert hd,← ih hD]
    have ha := hm.split d hdm D hD hd none 0
    simpa only [prob,M.no_hits hd,rate] using ha

theorem zero_marginal (hm : M.Independent) {d : ℕ} (hd : d ∈ M.gaps) :
    (∑ u ∈ M.sample, if M.mark d u = none then M.w u else 0) = 1 - M.b d := by
  simpa [empty_counts,rate,M.empty_prob hm] using
    hm.split d hd ∅ (empty_subset _) (not_mem_empty _) none 0

theorem success (hm : M.Independent) {d : ℕ} (hd : d ∈ M.gaps) :
    (∑ u ∈ M.sample, if M.mark d u = none then 0 else M.w u) = M.b d := by
  have h := M.zero_marginal hm hd
  have hh : (∑ u ∈ M.sample, if M.mark d u = none then M.w u else 0) +
      (∑ u ∈ M.sample, if M.mark d u = none then 0 else M.w u) = 1 := by
    rw [← sum_add_distrib,← hm.total]
    exact sum_congr rfl fun u _ => by split <;> simp
  linarith

theorem drop (hm : M.Independent) {d : ℕ} (hd : d ∈ M.gaps) (t : ι → ℕ) :
    |M.prob (M.gaps.erase d) t - M.prob M.gaps t| ≤ M.b d := by
  rw [prob,prob,← sum_sub_distrib,← M.success hm hd]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro u hu
  have hw := hm.nonneg u hu
  by_cases hz : M.mark d u = none
  · have hc := M.no_mark (not_mem_erase d M.gaps) hz
    rw [insert_erase hd] at hc
    simp [hc,hz]
  · rw [if_neg hz]
    split_ifs <;> simp [abs_of_nonneg hw,hw]

omit [Fintype ι] in
theorem bump {d : ℕ} (hd : d ∈ M.gaps) (u : Ω) (i : ι) (hi : M.mark d u = some i)
    (t : ι → ℕ) :
    M.counts M.gaps u = Function.update t i (t i + 1) ↔ M.counts (M.gaps.erase d) u = t := by
  have he (j : ι) := M.step (not_mem_erase d M.gaps) u j
  simp only [insert_erase hd,hi,Option.some.injEq] at he
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    rw [he j] at hj
    by_cases e : j = i
    · subst j
      simp at hj
      omega
    · simpa [e,Ne.symm e] using hj
  · intro h
    funext j
    rw [he j,h]
    by_cases e : j = i
    · subst j
      simp [Nat.add_comm]
    · simp [e,Ne.symm e]

theorem tally (t : ι → ℕ) (i : ι) (u : Ω) :
    let y := Function.update t i (t i + 1)
    ((t i : ℝ)+1) * (if M.counts M.gaps u = y then M.w u else 0) =
    ∑ d ∈ M.gaps, if M.mark d u = some i ∧ M.counts (M.gaps.erase d) u = t then M.w u else 0 := by
  dsimp only
  let y := Function.update t i (t i + 1)
  have hsum :
      (∑ d ∈ M.gaps, if M.mark d u = some i ∧ M.counts (M.gaps.erase d) u = t then M.w u else 0) =
       (M.counts M.gaps u i : ℝ) * (if M.counts M.gaps u = y then M.w u else 0) := by
    simp only [counts,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
    refine sum_congr rfl ?_
    intro d hd
    by_cases hc : M.mark d u = some i
    · have hb := M.bump hd u i hc t
      simp only [y,counts] at hb ⊢
      simp [hc,hb]
    · simp [hc]
  rw [hsum]
  by_cases hv : M.counts M.gaps u = y
  · change M.counts M.gaps u = Function.update t i (t i + 1) at hv
    simp [hv,y]
  · simp [y] at hv
    simp [y,hv]

theorem recurrence (hm : M.Independent) (t : ι → ℕ) (i : ι) :
    ((t i : ℝ)+1) * M.prob M.gaps (Function.update t i (t i + 1)) =
      ∑ d ∈ M.gaps, M.p d i * M.prob (M.gaps.erase d) t := by
  unfold prob
  rw [mul_sum]
  simp_rw [M.tally t i]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro d hd
  exact hm.split d hd _ (erase_subset _ _) (not_mem_erase d M.gaps) (some i) t

theorem recurrence_error (hm : M.Independent) (t : ι → ℕ) (i : ι) :
    |((t i : ℝ)+1) * M.prob M.gaps (Function.update t i (t i + 1)) -
      M.mean i * M.prob M.gaps t| ≤ M.cost := by
  rw [M.recurrence hm,mean,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d hd
  have hp := hm.positive d hd
  have hi : M.p d i ≤ M.b d := single_le_sum (fun j _ => hp j) (mem_univ i)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp i),sq]
  exact mul_le_mul hi (M.drop hm hd t) (abs_nonneg _) ((hp i).trans hi)

end Scheme
end Reversals.Trials
end
