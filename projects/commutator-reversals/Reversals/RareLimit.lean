import Reversals.Trials
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The rare-trial limit, with the sum of squares as error control

A direct proof via the zero probability and the recurrence at a marked
success. The maximum gap weight and the limiting cell means are the only
asymptotic inputs required from the analytic model. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Trials
open Finset Filter Topology Poisson

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exp_error (x : ℝ) (hx : 0 ≤ x) :
    |(1-x) - Real.exp (-x)| ≤ x^2 := by
  have hl := Real.add_one_le_exp (-x)
  have hu := Real.add_one_le_exp x
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have h1 := mul_le_mul_of_nonneg_left hu (Real.exp_pos (-x)).le
  have h2 := mul_le_mul_of_nonneg_left (show 1-x ≤ Real.exp (-x) by linarith) hx
  rw [abs_of_nonpos (by linarith : 1-x-Real.exp (-x) ≤ 0)]
  nlinarith

theorem product_error (D : Finset ℕ) (b : ℕ → ℝ)
    (hb : ∀ d ∈ D, 0 ≤ b d ∧ b d ≤ 1) :
    |(∏ d ∈ D, (1-b d)) - Real.exp (-(∑ d ∈ D, b d))| ≤ ∑ d ∈ D, b d ^ 2 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d D hd ih =>
    have h := hb d (mem_insert_self _ _)
    have hs : ∀ j ∈ D, 0 ≤ b j ∧ b j ≤ 1 := fun j hj => hb j (mem_insert_of_mem hj)
    have hn : 0 ≤ ∑ j ∈ D, b j := sum_nonneg fun j hj => (hs j hj).1
    rw [prod_insert hd,sum_insert hd,sum_insert hd,neg_add,Real.exp_add]
    let P := ∏ j ∈ D, (1-b j)
    let E := Real.exp (-(∑ j ∈ D, b j))
    have hE : |E| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr hn
    have hP : |1-b d| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h.2)]; linarith [h.1]
    refine (abs_sub_le _ ((1-b d)*E) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,add_comm (b d ^ 2)]
    exact add_le_add
      (by simpa only [one_mul] using mul_le_mul hP (ih hs) (abs_nonneg _) zero_le_one)
      (by simpa only [mul_one] using
        mul_le_mul (exp_error (b d) h.1) hE (abs_nonneg _) (sq_nonneg _))

theorem transport {f g e : ℕ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, |f n - g n| ≤ e n) :
    Tendsto f atTop (𝓝 a) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => g n - e n) _ _ from by simpa only [sub_zero] using hg.sub he)
    (show Tendsto (fun n => g n + e n) _ _ from by simpa only [add_zero] using hg.add he)
    (fun n => ?_) (fun n => ?_)
  · have h' := (abs_le.mp (h n)).1
    linarith
  · have h' := (abs_le.mp (h n)).2
    linarith

theorem poisson_rec (a : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * mass a (n+1) = a * mass a n := by
  simp only [mass,term,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hf : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp
  ring

theorem joint_rec (a : ι → ℝ) (t : ι → ℕ) (i : ι) :
    ((t i:ℝ)+1) * ∏ j, mass (a j) (Function.update t i (t i+1) j) =
      a i * ∏ j, mass (a j) (t j) := by
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self,← mul_assoc,poisson_rec]
  conv_rhs => rw [← mul_prod_erase _ _ (mem_univ i),← mul_assoc]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem count_step (t : ι → ℕ) (ht : t ≠ 0) :
    ∃ (k : ι → ℕ) (i : ι), t = Function.update k i (k i+1) ∧
       (∑ j, k j) < ∑ j, t j := by
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ j, t j = 0 from fun he => ht (funext he))
  let k := Function.update t i (t i - 1)
  refine ⟨k,i,?_,?_⟩
  · simp [k,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
  · have hk : ∑ j ∈ univ.erase i, k j = ∑ j ∈ univ.erase i, t j :=
      sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [← sum_erase_add _ k (mem_univ i),← sum_erase_add _ t (mem_univ i),hk]
    simp only [k,Function.update_self]
    omega

namespace Scheme
variable (M : Scheme Ω ι)
omit [DecidableEq ι] in
theorem total_mean : ∑ d ∈ M.gaps, M.b d = ∑ i, M.mean i := by
  unfold b mean
  rw [sum_comm]

theorem weight_range (hm : M.Independent) (d : ℕ) (hd : d ∈ M.gaps) :
    0 ≤ M.b d ∧ M.b d ≤ 1 :=
  ⟨sum_nonneg fun i _ => hm.positive d hd i,hm.bounded d hd⟩

theorem cost_le (hm : M.Independent) (δ : ℝ) (hδ : ∀ d ∈ M.gaps, M.b d ≤ δ) :
    M.cost ≤ δ * ∑ i, M.mean i := by
  rw [← total_mean,mul_sum]
  refine sum_le_sum ?_
  intro d hd
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hδ d hd) (M.weight_range hm d hd).1

theorem void_error (hm : M.Independent) :
    |M.prob M.gaps 0 - Real.exp (-(∑ i, M.mean i))| ≤ M.cost := by
  rw [M.void hm _ (Subset.refl _),← total_mean]
  exact product_error _ _ (M.weight_range hm)

end Scheme

variable (M : ℕ → Scheme Ω ι) (a : ι → ℝ)

theorem cost_limit (hi : ∀ n, (M n).Independent)
    (ha : ∀ i, Tendsto (fun n => (M n).mean i) atTop (𝓝 (a i)))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n, ∀ d ∈ (M n).gaps, (M n).b d ≤ δ n) :
    Tendsto (fun n => (M n).cost) atTop (𝓝 0) := by
  have h := hδ.mul (tendsto_finset_sum univ fun i _ => ha i)
  rw [zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun n => (M n).cost_le (hi n) _ (hb n))

theorem law (hi : ∀ n, (M n).Independent)
    (ha : ∀ i, Tendsto (fun n => (M n).mean i) atTop (𝓝 (a i)))
    (he : Tendsto (fun n => (M n).cost) atTop (𝓝 0)) (t : ι → ℕ) :
    Tendsto (fun n => (M n).prob (M n).gaps t) atTop (𝓝 (∏ i, mass (a i) (t i))) := by
  suffices hs : ∀ m, ∀ k : ι → ℕ, (∑ i, k i) = m →
      Tendsto (fun n => (M n).prob (M n).gaps k) atTop (𝓝 (∏ i, mass (a i) (k i))) from
    hs _ t rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k hk
    by_cases hz : k = 0
    · subst k
      simp only [Pi.zero_apply,mass_zero,← Real.exp_sum,sum_neg_distrib]
      exact transport (tendsto_finset_sum univ (fun i _ => ha i)).neg.rexp he
        (fun n => (M n).void_error (hi n))
    obtain ⟨j,i,rfl,hlt⟩ := count_step k hz
    have hj := ih _ (hlt.trans_eq hk) j rfl
    have ht := (ha i).mul hj
    have h := transport ht he (fun n => (M n).recurrence_error (hi n) j i)
    rw [← joint_rec] at h
    have hn : (j i:ℝ)+1 ≠ 0 := by positivity
    simpa only [mul_div_cancel_left₀ _ hn] using h.div_const ((j i:ℝ)+1)

/-- The disjoint-box limit used for both signs of the reference coordinate. -/
theorem rare_trials (hi : ∀ n, (M n).Independent)
    (ha : ∀ i, Tendsto (fun n => (M n).mean i) atTop (𝓝 (a i)))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n, ∀ d ∈ (M n).gaps, (M n).b d ≤ δ n) (t : ι → ℕ) :
    Tendsto (fun n => (M n).prob (M n).gaps t) atTop (𝓝 (∏ i, mass (a i) (t i))) :=
  law M a hi ha (cost_limit M a hi ha hδ hb) t

end Reversals.Trials
end
