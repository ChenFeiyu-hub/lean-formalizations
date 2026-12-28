import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Independent draws from a finite law

Both events are observed on the same draws. The bound uses no
independence of their indicators within a draw. The alphabet may be
the support of the count in a single window.
-/

noncomputable section
namespace Reversals.Sampling
open Finset Filter Topology

variable {α : Type*} [Fintype α]

structure Law (α : Type*) [Fintype α] where
  p : α → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def iid (P : Law α) (m : ℕ) : Law (Fin m → α) where
  p x := ∏ i, P.p (x i)
  pos x := prod_nonneg fun _ _ => P.pos _
  total := by
    have e := Fintype.prod_sum (κ:=fun _ : Fin m => α) (fun _ i => P.p i)
    simpa only [P.total,prod_const_one] using e.symm

def loss (P : Law α) (d : α → ℕ) (k : ℕ) :=
  ∑ x, if d x = k then 0 else P.p x

def bit (f : α → Bool) (x : α) : ℝ := if f x then 1 else 0
def mean (P : Law α) (f : α → Bool) := ∑ x, P.p x * bit f x

def residual (P : Law α) (f : α → Bool) (x : α) := bit f x - mean P f

def freq (f : α → Bool) {m : ℕ} (x : Fin m → α) := (∑ i, bit f (x i))/(m:ℝ)

def fluct (P : Law α) (f : α → Bool) {m : ℕ} (x : Fin m → α) :=
  ∑ i, residual P f (x i)

theorem centred (P : Law α) (f : α → Bool) :
    ∑ x, P.p x * residual P f x = 0 := by
  simp only [residual,mul_sub,sum_sub_distrib,← sum_mul,P.total,one_mul,mean,sub_self]

theorem bernoulli (P : Law α) (f : α → Bool) :
    ∑ x, P.p x * (residual P f x)^2 = mean P f * (1-mean P f) := by
  have h (x : α) : P.p x * (residual P f x)^2 =
      (1-2*mean P f) * (P.p x * bit f x) + P.p x * (mean P f)^2 := by
    unfold residual bit
    split <;> ring
  simp only [h,sum_add_distrib,← mul_sum,← sum_mul,P.total,mean]
  ring

theorem split_draw (P : Law α) (f : α → Bool) (m : ℕ) (g : ℝ → ℝ) :
    (∑ x, (iid P (m+1)).p x * g (fluct P f x)) =
    ∑ u, P.p u * ∑ v, (iid P m).p v * g (residual P f u + fluct P f v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => α)),Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [iid,fluct,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem fluct_zero (P : Law α) (f : α → Bool) (m : ℕ) :
    ∑ x, (iid P m).p x * fluct P f x = 0 := by
  induction m with
  | zero => simp [fluct]
  | succ m ih =>
    rw [split_draw P f m (fun z => z)]
    simp only [mul_add,sum_add_distrib,ih,add_zero,← sum_mul,(iid P m).total,one_mul]
    exact centred P f

theorem fluct_sq (P : Law α) (f : α → Bool) (m : ℕ) :
    ∑ x, (iid P m).p x * (fluct P f x)^2 = m * (mean P f * (1-mean P f)) := by
  induction m with
  | zero => simp [fluct]
  | succ m ih =>
    rw [split_draw P f m (fun z => z^2)]
    have h (u : α) :
        (∑ v, (iid P m).p v * (residual P f u + fluct P f v)^2) =
          (residual P f u)^2 + m * (mean P f * (1-mean P f)) := by
      have he (v : Fin m → α) :
          (iid P m).p v * (residual P f u + fluct P f v)^2 =
          (iid P m).p v * (residual P f u)^2 +
          (2 * residual P f u) * ((iid P m).p v * fluct P f v) +
          (iid P m).p v * (fluct P f v)^2 := by ring
      simp only [he,sum_add_distrib,← sum_mul,← mul_sum,(iid P m).total,fluct_zero,ih]
      ring
    simp only [h,mul_add,sum_add_distrib,bernoulli,← sum_mul,P.total,Nat.cast_succ]
    ring

theorem scaled (P : Law α) (f : α → Bool) {m : ℕ} (hm : 0 < m) (x : Fin m → α) :
    fluct P f x = (freq f x - mean P f)*m := by
  simp only [fluct,residual,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,freq,sub_mul,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  ring

def reports (f g : α → Bool) (m : ℕ) (d : ℝ → ℝ → ℕ) (x : Fin m → α) :=
  d (freq f x) (freq g x)

def Robust (P : Law α) (f g : α → Bool) (d : ℝ → ℝ → ℕ) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ x y, |x-mean P f| ≤ δ → |y-mean P g| ≤ δ → d x y = k

/-- The decoder may use both empirical frequencies, in any way. -/
theorem risk {P : Law α} {f g : α → Bool} {d : ℝ → ℝ → ℕ} {m k : ℕ} {δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (h : Robust P f g d k δ) :
    loss (iid P m) (reports f g m d) k ≤ 1 / (2*m*δ^2) := by
  have h1 (b : α → Bool) (x : Fin m → α) (he : δ < |freq b x - mean P b|) :
      (δ*m)^2 ≤ (fluct P b x)^2 := by
    rw [scaled _ _ hm,mul_pow,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le he.le 2
  have h2 (x : Fin m → α) :
      (if reports f g m d x = k then 0 else (iid P m).p x) * (δ*m)^2 ≤
      (iid P m).p x * (fluct P f x)^2 + (iid P m).p x * (fluct P g x)^2 := by
    have hx := (iid P m).pos x
    split
    · rw [zero_mul]
      positivity
    next hn =>
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hx
      rcases le_or_gt |freq f x - mean P f| δ with hf|hf
      · have hg : δ < |freq g x - mean P g| := lt_of_not_ge fun hg => hn (h _ _ hf hg)
        exact le_add_of_nonneg_of_le (sq_nonneg _) (h1 _ _ hg)
      exact le_add_of_le_of_nonneg (h1 _ _ hf) (sq_nonneg _)
  have hs := sum_le_sum (s:=univ) fun x _ => h2 x
  rw [← sum_mul,sum_add_distrib,fluct_sq,fluct_sq] at hs
  have hv : mean P f * (1-mean P f) + mean P g * (1-mean P g) ≤ 1/2 := by
    nlinarith [sq_nonneg (mean P f-1/2),sq_nonneg (mean P g-1/2)]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
  unfold loss
  nlinarith only [hs,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) m)]

end Reversals.Sampling
end
