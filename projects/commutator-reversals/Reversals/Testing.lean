import Reversals.Affinity

/-! # Stability of the finite testing bounds

The testing pair may be approximated by a pair with finite expansions.
Use the union of the two supports and their approximations as the
alphabet. Vanishing entries are allowed. -/

noncomputable section
namespace Reversals.Sampling
open Finset Real

variable {α : Type*} [Fintype α]

def distance (P Q : Law α) := ∑ x, |P.p x - Q.p x|

theorem loss_change (P Q : Law α) (d : α → ℕ) (k : ℕ) :
    |loss P d k - loss Q d k| ≤ distance P Q / 2 := by
  have he : 2*(loss P d k-loss Q d k) =
      ∑ x, if d x = k then Q.p x-P.p x else P.p x-Q.p x := by
    have hz : ∑ x, (Q.p x-P.p x) = 0 := by rw [sum_sub_distrib,P.total,Q.total,sub_self]
    rw [← add_zero (2*_),← hz,loss,loss,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split <;> ring
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← abs_of_pos (by norm_num : (0:ℝ) < 2),
    ← abs_mul,he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  split
  · exact (abs_sub_comm _ _).le
  exact le_rfl

theorem distance_iid (P Q : Law α) (m : ℕ) :
    distance (iid P m) (iid Q m) ≤ m * distance P Q := by
  induction m with
  | zero => simp [distance,iid]
  | succ m ih =>
    have ht (u : α) (v : Fin m → α) :
        |P.p u * (iid P m).p v - Q.p u * (iid Q m).p v| ≤
        |P.p u-Q.p u| * (iid P m).p v +
          Q.p u * |(iid P m).p v - (iid Q m).p v| := by
      have he := abs_add_le ((P.p u-Q.p u)*(iid P m).p v)
        (Q.p u*((iid P m).p v-(iid Q m).p v))
      rw [abs_mul,abs_mul,abs_of_nonneg ((iid P m).pos _),abs_of_nonneg (Q.pos _)] at he
      convert he using 2
      ring
    unfold distance
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => α)),Fintype.sum_prod_type]
    calc
      _ ≤ ∑ u, (|P.p u-Q.p u| + Q.p u * distance (iid P m) (iid Q m)) := by
        apply sum_le_sum
        intro u _
        have h := sum_le_sum (s:=univ) fun v _ => ht u v
        rw [sum_add_distrib,← mul_sum,← mul_sum,(iid P m).total,mul_one] at h
        simpa only [iid,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
          distance] using h
      _ ≤ _ := by
        simp only [sum_add_distrib,← sum_mul,Q.total,one_mul,Nat.cast_succ]
        unfold distance at ih ⊢
        linarith

/-- Comparison with any common reference weights. A bound on the
weighted square of the relative error suffices. -/
theorem hellinger_bound (P Q : Law α) (w R : α → ℝ) (L : ℝ)
    (hL : 0 < L) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, w x ≤ 2 * P.p x)
    (he : ∀ x, |P.p x-Q.p x| * L^2 ≤ w x * R x) :
    hellingerSq P Q ≤ 2*((∑ x, w x * R x ^ 2)/L^4) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < L^4),hellingerSq,sum_mul,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases h : w x = 0
  · have ht := he x
    rw [h,zero_mul] at ht
    have he' : P.p x = Q.p x :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left ht (by positivity)))
    simp [he',h]
  have hw' := lt_of_le_of_ne (hw x) (Ne.symm h)
  have hb : w x ≤ 2*(√(P.p x) + √(Q.p x))^2 := by
    apply (hp x).trans
    nlinarith [sq_sqrt (P.pos x),sq_sqrt (Q.pos x),Q.pos x,
      mul_nonneg (sqrt_nonneg (P.p x)) (sqrt_nonneg (Q.p x))]
  have hd : P.p x-Q.p x = (√(P.p x)-√(Q.p x))*(√(P.p x)+√(Q.p x)) := by
    nlinarith [sq_sqrt (P.pos x),sq_sqrt (Q.pos x)]
  have hh := pow_le_pow_left₀ (by positivity) (he x) 2
  rw [mul_pow,sq_abs,hd,mul_pow,mul_pow] at hh
  have h1 := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (√(P.p x)-√(Q.p x))^2*L^4 by positivity)
  apply le_of_mul_le_mul_left _ hw'
  nlinarith only [h1,hh]

theorem lower_with_error {P Q U V : Law α} {L C D : ℝ} {m k l : ℕ}
    (hL : 0 < L) (hc : 0 ≤ C) (hs : C/L^4 ≤ 1/2)
    (hd : hellingerSq P Q ≤ 2*(C/L^4)) (hm : (m:ℝ) ≤ D*L^4)
    (d : (Fin m → α) → ℕ) (hne : k ≠ l) :
    exp (-4*C*D)/2 - m * (distance P U + distance Q V) / 2 ≤
      loss (iid U m) d k + loss (iid V m) d l := by
  have h₁ := (abs_le.mp (loss_change (iid P m) (iid U m) d k)).2
  have h₂ := (abs_le.mp (loss_change (iid Q m) (iid V m) d l)).2
  linarith only [fourth_lower hL hc hs hd hm d hne,h₁,h₂,distance_iid P U m,distance_iid Q V m]

end Reversals.Sampling
end
