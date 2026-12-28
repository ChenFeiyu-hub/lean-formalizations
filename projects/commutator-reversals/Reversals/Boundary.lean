import Reversals.Spacing

/-! # Exact arithmetic for the boundary of the spacing experiment

For a non-dyadic value of η the integer z identifies the open dyadic bin
containing η. Only the ideal comparisons of Section 10 are used here. -/

set_option autoImplicit false
namespace Reversals.Boundary
open Scan

variable {σ r s l k z : ℕ} {η : ℝ}

def Residue (σ : ℕ) := σ = 1 ∨ σ = 3 ∨ σ = 5
def Bin (η : ℝ) (z : ℕ) := 2^z * η < 1 ∧ 1 < 2^(z+1) * η
def level (r s : ℕ) := (r-(9+3*s))/6
def correction (σ s : ℕ) := if s%2 = 1 ∧ σ = 3 then s-1 else 0
def bump (σ r s k : ℕ) := if k = level r s then correction σ s else 0
def excess (r s k : ℕ) := r-2-evenCeil s-4*k

def Step (σ r s z k : ℕ) :=
  9+3*s+6*k ≤ r ∧ z+2+evenCeil s+4*k < r ∧
  r ≤ z+2+evenCeil s+4*(k+1)+bump σ r s k

def Band (σ r s z : ℕ) :=
  9+3*s ≤ r ∧ z+2+evenCeil s < r ∧
  r ≤ z+2+evenCeil s+4*(level r s+1)+correction σ s

theorem exponent (h : Bin η z) (w u : ℕ) :
    (1 < 2^w * η ∧ 2^w * η < 2^u) ↔ z < w ∧ w ≤ z+u := by
  have hp : 0 < η := pos_of_mul_pos_right (zero_lt_one.trans h.2) (by positivity)
  have hlo : (2:ℝ)^(z+u)*η < 2^u := by
    rw [pow_add,mul_right_comm]
    simpa using mul_lt_mul_of_pos_right h.1 (by positivity : 0 < (2:ℝ)^u)
  have hhi : (2:ℝ)^u < 2^(z+1+u)*η := by
    rw [pow_add,mul_right_comm]
    simpa using mul_lt_mul_of_pos_right h.2 (by positivity : 0 < (2:ℝ)^u)
  have hmon : Monotone (fun n : ℕ => (2:ℝ)^n*η) :=
    fun _ _ hle => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) hp.le
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · by_contra! hn
      exact (not_lt.mpr ((hmon hn).trans h.1.le)) h1
    · by_contra! hn
      exact (not_lt.mpr (hhi.le.trans (hmon (by omega : z+1+u ≤ w)))) h2
  · rintro ⟨h1,h2⟩
    exact ⟨h.2.trans_le (hmon h1),(hmon h2).trans_lt hlo⟩

theorem ideal_iff (h : Bin η z) :
    (9+3*s+6*k ≤ r ∧ 1 < 2^(excess r s k)*η ∧
      2^(excess r s k)*η < 2^(4+bump σ r s k)) ↔ Step σ r s z k := by
  rw [exponent h,Step,excess,evenCeil]
  omega

theorem endpoint (hs : Residue σ) (hr : r = σ+9+6*l) (hk : 9+3*s+6*k ≤ r) :
    r = 9+3*s+6*k ↔ s%2 = 1 ∧ σ = 3 ∧ k = level r s := by
  unfold Residue at hs
  unfold level
  omega

/-- The exceptional second opponent has middle odd length q+2+s.
Its excess over j is w-4-(s-1), not w-4. -/
theorem forced_shift (hs : s%2 = 1) (hr : r = 9+3*s+6*k) :
    excess r s k = (3+2*k+s) + 4 + (s-1) := by
  unfold excess evenCeil
  omega

theorem shift_iff {n j : ℕ} (hn : n = 3*j+r) (hs : Residue σ)
    (hr : r = σ+9+6*l) (hk : 9+3*s+6*k ≤ r) :
    n = 3*(j+1+2*k+2+s) ↔ s%2 = 1 ∧ σ = 3 ∧ k = level r s := by
  rw [← endpoint hs hr hk]
  omega

theorem band_of_step (h : Step σ r s z k) : Band σ r s z := by
  unfold Step bump level at h
  unfold Band level
  split at h <;> omega

theorem step_of_band (h : Band σ r s z) :
    Step σ r s z (min (level r s) ((r-(z+2+evenCeil s)-1)/4)) := by
  unfold Band level at h
  unfold Step bump level
  split <;> omega

theorem unique_step (hk : Step σ r s z k) (hj : Step σ r s z l) : k = l := by
  unfold Step bump level at hk hj
  split at hk <;> split at hj <;> omega

theorem band_iff : Band σ r s z ↔ ∃! k, Step σ r s z k :=
  ⟨fun h => ⟨_,step_of_band h,fun _ hk => unique_step hk (step_of_band h)⟩,
    fun h => band_of_step h.exists.choose_spec⟩

theorem shrink_two (h : Band σ r (s+2) z) : Band σ r s z := by
  have hζ : correction σ (s+2) ≤ correction σ s + 2 := by
    unfold correction
    split_ifs <;> omega
  unfold Band level evenCeil at h ⊢
  omega

theorem shrink_odd (h : Band σ r (2*s+2) z) : Band σ r (2*s+1) z := by
  have hc : correction σ (2*s+2) = 0 := if_neg (by omega)
  unfold Band level evenCeil at h ⊢
  rw [hc] at h
  omega

theorem base_or_first (h : Band σ r s z) : Band σ r 0 z ∨ Band σ r 1 z := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    match s with
    | 0 => exact Or.inl h
    | 1 => exact Or.inr h
    | s+2 => exact ih s (by omega) (shrink_two h)

theorem new_iff (hs : Residue σ) (hr : r = σ+9+6*l) :
    (Band σ r 1 z ∧ ¬ Band σ r 0 z) ↔
      (σ = 3 ∨ σ = 5) ∧ z < σ+3+2*l ∧ σ+3+2*l ≤ z+2 := by
  unfold Residue at hs
  unfold Band level evenCeil correction
  split_ifs <;> omega

theorem new_unique {j : ℕ} (hs : Residue σ)
    (hi : Band σ (σ+9+6*l) 1 z ∧ ¬ Band σ (σ+9+6*l) 0 z)
    (hj : Band σ (σ+9+6*j) 1 z ∧ ¬ Band σ (σ+9+6*j) 0 z) : l = j := by
  have := (new_iff hs (l:=l) rfl).mp hi
  have := (new_iff hs (l:=j) rfl).mp hj
  omega

theorem returns_three (hr : r = 3+9+6*l) (hz : z < 6+2*l ∧ 6+2*l ≤ z+2) :
    Band 3 r s z ↔ s%2 = 1 ∧ s ≤ 2*l+1 := by
  unfold Band level evenCeil correction
  split_ifs <;> omega

theorem returns_five (hr : r = 5+9+6*l) (hz : z < 8+2*l ∧ 8+2*l ≤ z+2) :
    Band 5 r s z ↔ s = 1 := by
  unfold Band level evenCeil correction
  split_ifs <;> omega

theorem tail_three {h : ℕ} (hh : 1 ≤ h) :
    (∃ l, h ≤ l+1 ∧ z < 6+2*l ∧ 6+2*l ≤ z+2) ↔ 2*h+2 ≤ z := by
  constructor
  · rintro ⟨l,hl,hz⟩
    omega
  · intro
    exact ⟨(z-4)/2,by omega⟩

theorem tail_five :
    (∃ l, z < 8+2*l ∧ 8+2*l ≤ z+2) ↔ 6 ≤ z := by
  constructor
  · rintro ⟨l,hl⟩
    omega
  · intro
    exact ⟨(z-6)/2,by omega⟩

end Reversals.Boundary
