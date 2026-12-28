import Reversals.LogScale

/-! # A rational enclosure for the stated intensity

The mesh has 640 equal cells. All function values used for the two
inequalities are bounded via the integer routine in Fixed.
-/

noncomputable section
namespace Reversals.Numerics
open MeasureTheory Set Intensity Finset
set_option maxHeartbeats 2200000

def knot (i : ℕ) : ℝ := i/1920
def mid (i : ℕ) := lower (2*i+1) 3840
def pair (i : ℕ) := upper i 1920 + upper (i+1) 1920
def part (i : ℕ) : ℝ := ∫ x in knot i..knot (i+1), density x

theorem mesh_cell (i : ℕ) (hi : i < 640) :
    (mid i:ℝ) ≤ 1920 * digits * part i ∧ 3840 * digits * part i ≤ (pair i:ℝ) := by
  have h1 : (i:ℝ) < 640 := by exact_mod_cast hi
  have h2 : (i:ℝ)+1 ≤ 640 := by exact_mod_cast (show i+1 ≤ 640 by omega)
  have h3 : knot i < knot (i+1) := by unfold knot; push_cast; linarith
  have h4 : knot (i+1) ≤ 1/3 := by unfold knot; push_cast; linarith
  obtain ⟨hl,hu⟩ := cell (show 0 ≤ knot i by unfold knot; positivity) h3 h4
  have he : knot (i+1) - knot i = 1/1920 := by unfold knot; push_cast; ring
  have hm : (knot i + knot (i+1))/2 = ((2*i+1:ℕ):ℝ)/3840 := by unfold knot; push_cast; ring
  rw [he,hm] at hl
  rw [he] at hu
  have hd : (0:ℝ) ≤ digits := Nat.cast_nonneg _
  have ha : (mid i:ℝ) ≤ digits * density (((2*i+1:ℕ):ℝ)/3840) :=
    (estimate (2*i+1) 3840 (by omega)).1
  have hb : digits * density (knot i) ≤ (upper i 1920:ℝ) := by
    simpa only [Nat.cast_ofNat,knot] using (estimate i 1920 (by omega)).2
  have hc : digits * density (knot (i+1)) ≤ (upper (i+1) 1920:ℝ) := by
    simpa only [Nat.cast_ofNat,knot] using (estimate (i+1) 1920 (by omega)).2
  rw [pair,Nat.cast_add,part]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl hd,mul_le_mul_of_nonneg_left hu hd]

theorem part_sum : ∑ i ∈ range 640, part i = total := by
  have h (i : ℕ) (hi : i < 640) : IntervalIntegrable density volume (knot i) (knot (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    have hl : knot i ≤ knot (i+1) := by unfold knot; push_cast; linarith
    rw [uIcc_of_le hl]
    have hb : (i:ℝ)+1 ≤ 640 := by exact_mod_cast (show i+1 ≤ 640 by omega)
    apply density_continuous.mono (Icc_subset_Icc _ _)
    · unfold knot; positivity
    · unfold knot; push_cast; linarith
  unfold part total
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=knot) h,
    show knot 0 = 0 by norm_num [knot],show knot 640 = 1/3 by norm_num [knot]]

theorem enclosure : (accumulate mid 640:ℝ) ≤ 1920 * digits * total ∧
    3840 * digits * total ≤ (accumulate pair 640:ℝ) := by
  rw [cast_sum,cast_sum,← part_sum,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i hi => (mesh_cell i (mem_range.mp hi)).1,
    sum_le_sum fun i hi => (mesh_cell i (mem_range.mp hi)).2⟩

end Reversals.Numerics
end
