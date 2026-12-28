import Reversals.Signed
import Reversals.Joint
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Lebesgue lengths of marked cells, and two equal Poisson intensities -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Signed

open MeasureTheory Set Poisson

variable {ρ a b x : ℝ} {k : ℕ}

/-- Offset k and fractional position strictly between a and b. -/
def cell (ρ : ℝ) (k : ℕ) (a b : ℝ) :=
  {x | Shell ρ k x ∧ decode ρ k x ∈ Ioo a b}

theorem cell_eq (hp : 0 < ρ) (hl : ρ < 1) (ha : 0 ≤ a) (hb : b ≤ 1) (k : ℕ) :
    cell ρ k a b = Ioo (encode ρ k b) (encode ρ k a) := by
  ext x
  have h1 : encode ρ k b < x ↔ decode ρ k x < b := by
    simpa only [recover hp hl] using
      (encode_lt (k:=k) (a:=b) (b:=decode ρ k x) hp hl)
  have h2 : x < encode ρ k a ↔ a < decode ρ k x := by
    simpa only [recover hp hl] using
      (encode_lt (k:=k) (a:=decode ρ k x) (b:=a) hp hl)
  simp only [cell,mem_setOf_eq,mem_Ioo,h1,h2,shell_decode hp hl]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩, fun h =>
    ⟨⟨ha.trans_lt h.2,h.1.trans_le hb⟩,h.2,h.1⟩⟩

theorem end_difference (ρ : ℝ) (k : ℕ) (a b : ℝ) :
    encode ρ k a - encode ρ k b = weight ρ k * (b-a) := by
  unfold encode weight
  ring

theorem length (hp : 0 < ρ) (hl : ρ < 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (k : ℕ) :
    volume.real (cell ρ k a b) = weight ρ k * (b-a) := by
  rw [cell_eq hp hl ha hb,Real.volume_real_Ioo,end_difference,
    max_eq_left (mul_nonneg (weight_pos hp hl k).le (sub_nonneg.mpr hab.le))]

theorem reflected_length (hp : 0 < ρ) (hl : ρ < 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (k : ℕ) :
    volume.real {x : ℝ | -x ∈ cell ρ k a b} = weight ρ k * (b-a) := by
  have he : {x : ℝ | -x ∈ cell ρ k a b} = Ioo (-encode ρ k a) (-encode ρ k b) := by
    ext x
    rw [cell_eq hp hl ha hb]
    simp only [mem_setOf_eq,mem_Ioo]
    constructor <;> intro <;> constructor <;> linarith
  rw [he,Real.volume_real_Ioo,neg_sub_neg,end_difference,
    max_eq_left (mul_nonneg (weight_pos hp hl k).le (sub_nonneg.mpr hab.le))]

theorem split_length (hp : 0 < ρ) (hl : ρ < 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (k : ℕ) (shift : ℝ) :
    volume.real {x : ℝ | 2*x-shift ∈ cell ρ k a b} = weight ρ k * (b-a)/2 := by
  have he : {x : ℝ | 2*x-shift ∈ cell ρ k a b} =
      Ioo ((encode ρ k b + shift)/2) ((encode ρ k a + shift)/2) := by
    ext x
    rw [cell_eq hp hl ha hb]
    simp only [mem_setOf_eq,mem_Ioo]
    constructor <;> intro <;> constructor <;> linarith
  rw [he,Real.volume_real_Ioo,← sub_div,add_sub_add_right_eq_sub,end_difference,
    max_eq_left (by have := weight_pos hp hl k; have := sub_pos.mpr hab; positivity)]

theorem cell_bounds (hx : x ∈ cell ρ k a b) (hp : 0 < ρ) (hl : ρ < 1) :
    0 < x ∧ x < 1 :=
  ⟨(pow_pos hp (k+1)).trans hx.1.1,hx.1.2.trans_le (pow_le_one₀ hp.le hl.le)⟩

theorem sides_disjoint (hp : 0 < ρ) (hl : ρ < 1) (k r : ℕ) (a b c d : ℝ) :
    Disjoint (cell ρ k a b) {x : ℝ | -x ∈ cell ρ r c d} := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h1 := (cell_bounds hx hp hl).1
  have h2 := (cell_bounds (x:= -x) (k:=r) (a:=c) (b:=d) hy hp hl).1
  linarith

theorem halves_disjoint (hp : 0 < ρ) (hl : ρ < 1) (k r : ℕ) (a b c d : ℝ) :
    Disjoint {x : ℝ | 2*x ∈ cell ρ k a b} {x : ℝ | 2*x-1 ∈ cell ρ r c d} := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h1 := (cell_bounds (x:=2*x) (k:=k) (a:=a) (b:=b) hx hp hl).2
  have h2 := (cell_bounds (x:=2*x-1) (k:=r) (a:=c) (b:=d) hy hp hl).1
  linarith

/-- Conditional binomial split, in joint-mass form so it applies also to
the degenerate zero-intensity case. -/
theorem equal_split (a : ℝ) (i j : ℕ) :
    mass (a/2) i * mass (a/2) j =
    mass a (i+j) * ((i+j).choose j : ℝ) * (1/2:ℝ)^(i+j) := by
  have hfac : ((i+j).choose j : ℝ)*i.factorial*j.factorial = (i+j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hf : (i.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hg : (j.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hfg : ((i+j).factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (i+j).factorial_ne_zero
  unfold mass term
  rw [mul_mul_mul_comm,← Real.exp_add,show -(a/2) + -(a/2) = -a by ring,
    div_mul_div_comm,← pow_add,div_pow,one_div,inv_pow]
  field_simp
  rw [← hfac]
  ring

end Reversals.Signed
end
