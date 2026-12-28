import Reversals.Sampling

/-! # Two-period testing and the fourth power

The finite calculation applies to any pair of laws, without positivity
of every mass. The small Hellinger distance of the two approximating
laws and the accuracy of their approximation are analytic inputs.
-/

noncomputable section
namespace Reversals.Sampling
open Finset Filter Topology Real

variable {α : Type*} [Fintype α]

def affinity (P Q : Law α) := ∑ x, √(P.p x) * √(Q.p x)

def hellingerSq (P Q : Law α) := ∑ x, (√(P.p x) - √(Q.p x))^2

theorem identity (P Q : Law α) : hellingerSq P Q = 2*(1-affinity P Q) := by
  have he (x : α) :
      (√(P.p x)-√(Q.p x))^2 = P.p x + Q.p x - 2*(√(P.p x)*√(Q.p x)) := by
    nlinarith only [sq_sqrt (P.pos x),sq_sqrt (Q.pos x)]
  simp only [hellingerSq,he,sum_sub_distrib,sum_add_distrib,← mul_sum,P.total,Q.total,affinity]
  ring

theorem square_root (P : Law α) (m : ℕ) (x : Fin m → α) :
    √((iid P m).p x) = ∏ i, √(P.p (x i)) := by
  have hp : 0 ≤ ∏ i, √(P.p (x i)) := prod_nonneg fun _ _ => sqrt_nonneg _
  have he : (∏ i, √(P.p (x i)))^2 = (iid P m).p x := by
    rw [← prod_pow]
    simp only [iid,sq_sqrt (P.pos _)]
  rw [← he,sqrt_sq hp]

theorem power (P Q : Law α) (m : ℕ) :
    affinity (iid P m) (iid Q m) = (affinity P Q)^m := by
  have h := Fintype.prod_sum (κ:=fun _ : Fin m => α)
    (fun _ x => √(P.p x) * √(Q.p x))
  simp only [affinity,square_root,← prod_mul_distrib]
  simpa only [prod_const,card_univ,Fintype.card_fin] using h.symm

theorem overlap (P Q : Law α) :
    (affinity P Q)^2 ≤ 2 * ∑ x, min (P.p x) (Q.p x) := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun x => √(min (P.p x) (Q.p x))) (fun x => √(max (P.p x) (Q.p x)))
  have ht (x : α) : √(min (P.p x) (Q.p x)) * √(max (P.p x) (Q.p x)) =
      √(P.p x) * √(Q.p x) := by
    rcases le_total (P.p x) (Q.p x) with hx|hx
    · rw [min_eq_left hx,max_eq_right hx]
    rw [min_eq_right hx,max_eq_left hx,mul_comm]
  have hl (x : α) := le_min (P.pos x) (Q.pos x)
  have hu (x : α) : 0 ≤ max (P.p x) (Q.p x) := (P.pos x).trans (le_max_left _ _)
  simp only [ht,sq_sqrt (hl _),sq_sqrt (hu _)] at h
  apply h.trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => hl x)
  calc
    _ ≤ ∑ x, (P.p x + Q.p x) :=
      sum_le_sum fun x _ => max_le (le_add_of_nonneg_right (Q.pos x))
        (le_add_of_nonneg_left (P.pos x))
    _ = _ := by rw [sum_add_distrib,P.total,Q.total]; norm_num

theorem pair (P Q : Law α) (d : α → ℕ) {k l : ℕ} (hne : k ≠ l) :
    (affinity P Q)^2/2 ≤ loss P d k + loss Q d l := by
  unfold loss
  rw [← sum_add_distrib]
  have h := overlap P Q
  apply le_trans (b:=∑ x, min (P.p x) (Q.p x)) (by linarith)
  apply sum_le_sum
  intro x _
  by_cases he : d x = k
  · simp [he,hne]
  simp only [if_neg he]
  exact (min_le_left _ _).trans (le_add_of_nonneg_right (by split; exact le_rfl; exact Q.pos _))

theorem exponential {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    exp (-2*u) ≤ 1-u := by
  have hv : 0 < 1-u := by linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at he
  have hb : (1-u)⁻¹ ≤ 1+2*u := by
    rw [inv_le_iff_one_le_mul₀ hv]
    nlinarith
  exact (le_log_iff_exp_le hv).mp (by linarith)

theorem power_floor {P Q : Law α} {u : ℝ} {m k l : ℕ}
    (hu : u ≤ 1) (hd : hellingerSq P Q ≤ 2*u)
    (d : (Fin m → α) → ℕ) (hne : k ≠ l) :
    (1-u)^(2*m)/2 ≤ loss (iid P m) d k + loss (iid Q m) d l := by
  have he : 1-u ≤ affinity P Q := by rw [identity] at hd; linarith
  apply le_trans _ (pair _ _ _ hne)
  rw [power,← pow_mul,mul_comm m 2]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) he _) (by norm_num)

theorem fourth_floor {L C D : ℝ} {m : ℕ}
    (hL : 0 < L) (hc : 0 ≤ C) (hs : C/L^4 ≤ 1/2) (hm : (m:ℝ) ≤ D*L^4) :
    exp (-4*C*D)/2 ≤ (1-C/L^4)^(2*m)/2 := by
  have ha := exponential (by positivity : 0 ≤ C/L^4) hs
  refine div_le_div_of_nonneg_right (le_trans ?_
    (pow_le_pow_left₀ (exp_pos _).le ha (2*m))) (by norm_num)
  rw [← exp_nat_mul,exp_le_exp]
  have hx := mul_le_mul_of_nonneg_right hm (show 0 ≤ C/L^4 by positivity)
  have he : D*L^4*(C/L^4) = C*D := by field_simp; ring
  rw [he] at hx
  push_cast
  linarith

/-- At bounded fourth-power scale the sum of the two error probabilities
has a strictly positive lower bound, even for a decoder of all counts. -/
theorem fourth_lower {P Q : Law α} {L C D : ℝ} {m k l : ℕ}
    (hL : 0 < L) (hc : 0 ≤ C) (hs : C/L^4 ≤ 1/2)
    (hd : hellingerSq P Q ≤ 2*(C/L^4)) (hm : (m:ℝ) ≤ D*L^4)
    (d : (Fin m → α) → ℕ) (hne : k ≠ l) :
    exp (-4*C*D)/2 ≤ loss (iid P m) d k + loss (iid Q m) d l := by
  exact (fourth_floor hL hc hs hm).trans (power_floor (by linarith) hd d hne)

theorem fourth_upper {P : Law α} {f g : α → Bool} {d : ℝ → ℝ → ℕ} {m k : ℕ} {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hm : 0 < m) (h : Robust P f g d k (c/L^2)) :
    loss (iid P m) (reports f g m d) k ≤ (1/(2*c^2)) * ((m:ℝ)/L^4)⁻¹ := by
  apply (risk hm (by positivity) h).trans_eq
  field_simp
  ring

/-- A uniform deterministic inversion radius implies consistency along
every sequence above the fourth-power scale. -/
theorem consistency {err L : ℕ → ℝ} {m : ℕ → ℕ} {c : ℝ}
    (hp : ∀ᶠ n in atTop, 0 ≤ err n)
    (hb : ∀ᶠ n in atTop, err n ≤ (1/(2*c^2)) * ((m n:ℝ)/(L n)^4)⁻¹)
    (hm : Tendsto (fun n => (m n:ℝ)/(L n)^4) atTop atTop) :
    Tendsto err atTop (𝓝 0) := by
  have hz := hm.inv_tendsto_atTop.const_mul (1/(2*c^2))
  rw [mul_zero] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz hp hb

end Reversals.Sampling
end
