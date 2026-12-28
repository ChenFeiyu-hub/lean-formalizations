import Reversals.Scan
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! # Signed coordinate and deterministic stability of decoding -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Signed
open Filter Topology

def coord (L R T : ℝ) := (R-T)/(R-L)
def frac (a x b : ℝ) := (a-x)/(a-b)
def weight (ρ : ℝ) (k : ℕ) := (1-ρ)*ρ^k
def encode (ρ : ℝ) (k : ℕ) (u : ℝ) := ρ^k*(1-(1-ρ)*u)
def decode (ρ : ℝ) (k : ℕ) (x : ℝ) := (1-x/ρ^k)/(1-ρ)
def Shell (ρ : ℝ) (k : ℕ) (x : ℝ) := ρ^(k+1) < x ∧ x < ρ^k

variable {L R T a b x ρ u : ℝ} {k r : ℕ}

theorem coord_lt (h : L < R) : coord L R a < coord L R b ↔ b < a := by
  rw [coord,coord,div_lt_div_iff_of_pos_right (sub_pos.mpr h)]
  constructor <;> intro <;> linarith

theorem reference (h : L < R) :
    (0 < coord L R T ∧ coord L R T < 1) ↔ L < T ∧ T < R := by
  rw [coord,lt_div_iff₀ (sub_pos.mpr h),div_lt_iff₀ (sub_pos.mpr h)]
  constructor <;> intro <;> constructor <;> linarith

theorem lower (h : L < R) :
    (a < T ∧ T < b) ↔ coord L R b < coord L R T ∧ coord L R T < coord L R a := by
  rw [coord_lt h,coord_lt h,and_comm]

theorem upper (h : L < R) :
    (b < T ∧ T < a) ↔ -coord L R b < -coord L R T ∧ -coord L R T < -coord L R a := by
  rw [neg_lt_neg_iff,neg_lt_neg_iff,coord_lt h,coord_lt h]

theorem affine (h : L < R) :
    frac (coord L R a) (coord L R T) (coord L R b) = (T-a)/(b-a) := by
  have hn : R-L ≠ 0 := (sub_pos.mpr h).ne'
  rw [frac,coord,coord,coord,← sub_div,← sub_div,div_div_div_cancel_right₀ hn]
  congr 1 <;> ring

theorem reflect (a x b : ℝ) : frac (-a) (-x) (-b) = frac a x b := by
  unfold frac
  rw [show -a - -x = -(a-x) by ring, show -a - -b = -(a-b) by ring,neg_div_neg_eq]

theorem stability {A B ε : ℝ} (ha : |a-A| ≤ ε) (hb : |b-B| ≤ ε) :
    (B+ε < x ∧ x < A-ε → b < x ∧ x < a) ∧
    (b < x ∧ x < a → B-ε < x ∧ x < A+ε) := by
  rw [abs_le] at ha hb
  constructor <;> intro <;> constructor <;> linarith

/-- If the perturbed bracket has length at least w, each endpoint error
is amplified by at most 1/w for a point of the ideal bracket. -/
theorem fraction_error {A B ε w : ℝ} (ha : |a-A| ≤ ε) (hb : |b-B| ≤ ε)
    (h : B < x ∧ x < A) (hw : 0 < w) (hgap : w ≤ a-b) :
    |frac a x b - frac A x B| ≤ ε/w := by
  have hg : 0 < a-b := hw.trans_le hgap
  have hG : 0 < A-B := by linarith
  have he : 0 ≤ ε := (abs_nonneg _).trans ha
  have hid : frac a x b - frac A x B =
      ((a-A)*(x-B)+(b-B)*(A-x))/((a-b)*(A-B)) := by
    unfold frac
    field_simp
    ring
  rw [hid,abs_div,abs_of_pos (mul_pos hg hG)]
  refine le_trans ?_ (div_le_div_of_nonneg_left he hw hgap)
  rw [div_le_div_iff₀ (mul_pos hg hG) hg]
  have hi : |(a-A)*(x-B)+(b-B)*(A-x)| ≤ ε*(A-B) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr h.1),abs_of_pos (sub_pos.mpr h.2)]
    nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h.1.le),
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h.2.le)]
  exact (mul_le_mul_of_nonneg_right hi hg.le).trans_eq (by ring)

theorem geometry {v : ℝ} (hv : 0 < v) (hu : v ≤ 1/3) :
    0 < (v/(1-v))^2 ∧ (v/(1-v))^2 ≤ 1/4 := by
  have h : 0 < 1-v := by linarith
  have hz : 0 < v/(1-v) := div_pos hv h
  have hl : v/(1-v) ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith)
  exact ⟨pow_pos hz _,by nlinarith⟩

theorem width (ρ : ℝ) (k : ℕ) : ρ^k - ρ^(k+1) = weight ρ k := by
  rw [weight,pow_succ]
  ring

theorem weight_pos (hp : 0 < ρ) (hl : ρ < 1) (k : ℕ) : 0 < weight ρ k :=
  mul_pos (sub_pos.mpr hl) (pow_pos hp _)

theorem sum_weights (hp : 0 ≤ ρ) (hl : ρ < 1) : HasSum (weight ρ) 1 := by
  have hh := (hasSum_geometric_of_lt_one hp hl).mul_left (1-ρ)
  simpa only [weight,mul_inv_cancel₀ (sub_pos.mpr hl).ne'] using hh

theorem fraction_decode (hp : 0 < ρ) (k : ℕ) (x : ℝ) :
    frac (ρ^k) x (ρ^(k+1)) = decode ρ k x := by
  have hn : 0 < ρ^k := pow_pos hp _
  rw [frac,width,weight,decode,div_mul_eq_div_div_swap,sub_div,div_self hn.ne']

theorem roundtrip (hp : 0 < ρ) (hl : ρ < 1) (k : ℕ) (u : ℝ) :
    decode ρ k (encode ρ k u) = u := by
  have hg := sub_pos.mpr hl
  rw [decode,encode,mul_div_cancel_left₀ _ (pow_pos hp _).ne']
  field_simp

theorem recover (hp : 0 < ρ) (hl : ρ < 1) (k : ℕ) (x : ℝ) :
    encode ρ k (decode ρ k x) = x := by
  have hg := sub_pos.mpr hl
  rw [encode,decode,mul_div_cancel₀ _ hg.ne']
  field_simp

theorem encode_lt (hp : 0 < ρ) (hl : ρ < 1) :
    encode ρ k a < encode ρ k b ↔ b < a := by
  rw [encode,encode,mul_lt_mul_left (pow_pos hp _),
    sub_lt_sub_iff_left, mul_lt_mul_left (sub_pos.mpr hl)]

@[simp] theorem encode_zero (ρ : ℝ) (k : ℕ) : encode ρ k 0 = ρ^k := by simp [encode]
@[simp] theorem encode_one (ρ : ℝ) (k : ℕ) : encode ρ k 1 = ρ^(k+1) := by
  simp [encode,pow_succ]

theorem shell_encode (hp : 0 < ρ) (hl : ρ < 1) :
    Shell ρ k (encode ρ k u) ↔ 0 < u ∧ u < 1 := by
  rw [Shell,← encode_one,← encode_zero,encode_lt hp hl,encode_lt hp hl,and_comm]

theorem shell_decode (hp : 0 < ρ) (hl : ρ < 1) :
    Shell ρ k x ↔ 0 < decode ρ k x ∧ decode ρ k x < 1 := by
  rw [← shell_encode hp hl,recover hp hl]

theorem unique (hp : 0 < ρ) (hl : ρ < 1) (hk : Shell ρ k x) (hr : Shell ρ r x) :
    k = r := by
  rcases lt_trichotomy k r with h|h|h
  · exact (not_lt.mpr (pow_le_pow_of_le_one hp.le hl.le h) (hk.1.trans hr.2)).elim
  · exact h
  · exact (not_lt.mpr (pow_le_pow_of_le_one hp.le hl.le h) (hr.1.trans hk.2)).elim

theorem cover (hp : 0 < ρ) (hl : ρ < 1) (hx : 0 < x) (h1 : x < 1)
    (hne : ∀ k : ℕ, x ≠ ρ^k) : ∃! k, Shell ρ k x := by
  have hex : ∃ k : ℕ, ρ^k < x :=
    ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl)).2 _ hx).exists
  classical
  let m := Nat.find hex
  have hm : ρ^m < x := Nat.find_spec hex
  have hm0 : 0 < m := by
    by_contra! hz
    rw [show m = 0 by omega,pow_zero] at hm
    exact (not_lt.mpr h1.le) hm
  have hk : Shell ρ (m-1) x := by
    constructor
    · rwa [Nat.sub_add_cancel hm0]
    · exact lt_of_le_of_ne (le_of_not_gt (Nat.find_min hex (Nat.sub_lt hm0 Nat.zero_lt_one)))
        (hne (m-1))
  exact ⟨m-1,hk,fun _ hr => unique hp hl hr hk⟩

end Reversals.Signed
end
