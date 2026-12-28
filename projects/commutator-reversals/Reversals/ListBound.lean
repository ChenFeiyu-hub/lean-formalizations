import Reversals.Inversion

/-! # Total variation of finite list laws from inclusion probabilities

The final bound uses the upper tail of only the comparison measure. No
normalization assumption is made on either measure. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Inversion
open Finset
variable {α : Type*} [DecidableEq α]
variable (U : Finset α) (ν μ : Finset α → ℝ) (h : ℕ)

def incl (S : Finset α) := ∑ T ∈ U.powerset, ν T * inc S T

def D (k : ℕ) := ∑ S ∈ U.powersetCard k, |incl U ν S - incl U μ S|

def factorialMass (k : ℕ) := ∑ S ∈ U.powersetCard k, incl U ν S

def approx (F : Finset α) :=
  ∑ k ∈ range h, (-1:ℝ)^(k-F.card) *
    ∑ S ∈ U.powersetCard k, inc F S * incl U ν S

theorem restrict_sum (T : Finset α) (ht : T ⊆ U) (f : Finset α → ℝ) :
    ∑ S ∈ T.powersetCard h, f S =
      ∑ S ∈ U.powersetCard h, f S * inc S T := by
  have he : (U.powersetCard h).filter (fun S => S ⊆ T) = T.powersetCard h := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨a.1.trans ht,a.2⟩,a.1⟩⟩
  conv_lhs => rw [← he,sum_filter]
  simp only [inc,mul_ite,mul_one,mul_zero]

theorem exchange (f : Finset α → ℝ) :
    ∑ T ∈ U.powerset, ν T * ∑ S ∈ T.powersetCard h, f S =
      ∑ S ∈ U.powersetCard h, f S * incl U ν S := by
  calc
    _ = ∑ T ∈ U.powerset, ν T * ∑ S ∈ U.powersetCard h, f S * inc S T := by
      refine sum_congr rfl ?_
      intro T ht
      rw [restrict_sum U h T (mem_powerset.mp ht)]
    _ = _ := by
      simp only [mul_sum,incl]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem expand (F : Finset α) :
    approx U ν h F = ∑ T ∈ U.powerset, ν T * kernel h F T := by
  unfold approx kernel row
  simp only [mul_sum]
  rw [sum_comm (s:=U.powerset)]
  refine sum_congr rfl ?_
  intro k _
  have he := congrArg (fun x : ℝ => (-1:ℝ)^(k-F.card) * x) (exchange U ν k (inc F))
  simpa only [mul_sum,mul_left_comm,mul_assoc,mul_comm] using he.symm

theorem discrepancy (hn : ∀ T ⊆ U, 0 ≤ ν T) :
    ∑ F ∈ U.powerset, |approx U ν h F - ν F| ≤
      (2:ℝ)^h * factorialMass U ν h := by
  calc
    _ ≤ ∑ F ∈ U.powerset, ∑ T ∈ U.powerset,
        ν T * |kernel h F T - delta F T| := by
      refine sum_le_sum ?_
      intro F hf
      have hδ : (∑ T ∈ U.powerset, ν T * delta F T) = ν F := by
        simp [delta,mul_ite,hf]
      rw [expand]
      conv_lhs => rhs; rw [← hδ]
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum ?_
      intro T ht
      rw [← mul_sub,abs_mul,abs_of_nonneg (hn T (mem_powerset.mp ht))]
    _ ≤ ∑ T ∈ U.powerset, ν T * ∑ _ ∈ T.powersetCard h, (2:ℝ)^h := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro T ht
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (column (mem_powerset.mp ht) h) (hn _ (mem_powerset.mp ht))
    _ = _ := by
      rw [exchange U ν h (fun _ => (2:ℝ)^h)]
      exact (mul_sum _ _ _).symm

theorem approx_diff :
    ∑ F ∈ U.powerset, |approx U ν h F - approx U μ h F| ≤
      ∑ k ∈ range h, (2:ℝ)^k * D U ν μ k := by
  calc
    _ ≤ ∑ F ∈ U.powerset, ∑ k ∈ range h, ∑ S ∈ U.powersetCard k,
        inc F S * |incl U ν S - incl U μ S| := by
      refine sum_le_sum ?_
      intro F _
      rw [approx,approx,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro k _
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro S _
      rw [← mul_sub,abs_mul,abs_of_nonneg (inc_nonneg F S)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro k _
      rw [sum_comm,D,mul_sum]
      refine sum_congr rfl ?_
      intro S hs
      obtain ⟨hsu,hc⟩ := mem_powersetCard.mp hs
      rw [← sum_mul,sum_inc hsu,hc]

theorem mass_le : factorialMass U ν h ≤ D U ν μ h + factorialMass U μ h := by
  rw [factorialMass,D,factorialMass,← sum_add_distrib]
  exact sum_le_sum fun S _ => sub_le_iff_le_add.mp (le_abs_self (incl U ν S - incl U μ S))

/-- The inequality in Section 7, including all lists of size at least h. -/
theorem invert (hn : ∀ T ⊆ U, 0 ≤ ν T) (hm : ∀ T ⊆ U, 0 ≤ μ T) :
    ∑ F ∈ U.powerset, |ν F - μ F| ≤
      (∑ k ∈ range (h+1), (2:ℝ)^k * D U ν μ k) +
        (2:ℝ)^(h+1) * factorialMass U μ h := by
  have ht : ∑ F ∈ U.powerset, |ν F - μ F| ≤
      (∑ F ∈ U.powerset, |approx U ν h F - ν F|) +
      (∑ F ∈ U.powerset, |approx U ν h F - approx U μ h F|) +
      (∑ F ∈ U.powerset, |approx U μ h F - μ F|) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum ?_
    intro F _
    refine (abs_sub_le _ (approx U μ h F) _).trans (add_le_add_right ?_ _)
    rw [abs_sub_comm (approx U ν h F) (ν F)]
    exact abs_sub_le _ _ _
  refine ht.trans ?_
  have h1 := discrepancy U ν h hn
  have h2 := discrepancy U μ h hm
  have h3 := approx_diff U ν μ h
  have h4 := mul_le_mul_of_nonneg_left (mass_le U ν μ h) (by positivity : 0 ≤ (2:ℝ)^h)
  rw [sum_range_succ,pow_succ]
  linarith

end Reversals.Inversion
end
