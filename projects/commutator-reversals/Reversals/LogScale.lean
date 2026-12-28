import Reversals.Fixed

/-! # Reducing the logarithm to the interval for the integer sum

For v ≥ 3u, the exponent k puts (v-u)/u between 2^k and 2^(k+1).
Both logarithms are then bounded by the same fixed-point lemma.
-/

noncomputable section
namespace Reversals.Numerics
open Real Intensity
set_option maxHeartbeats 2400000

variable {u v : ℕ}

theorem levels (hu : 0 < u) (hv : 3*u ≤ v) :
    1 ≤ level u v ∧ 2^level u v*u ≤ v-u ∧ v-u < 2^(level u v+1)*u := by
  have hp : 2 ≤ (v-u)/u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  rw [level_eq (by omega : 0 < (v-u)/u)]
  exact ⟨Nat.log_pos (by decide) hp,(Nat.le_div_iff_mul_le hu).mp
    (Nat.pow_log_le_self 2 (by omega)),(Nat.div_lt_iff_lt_mul hu).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) _)⟩

theorem bot_pos (hu : 0 < u) (hv : 3*u ≤ v) : 0 < bot u v := by
  have h := (levels hu hv).1
  rw [bot,baseLog,allowance]
  have hs : series 1 2 = 693147180293 := by decide +kernel
  rw [hs]
  omega

theorem ell_scale (hu : 0 < u) (hv : 3*u ≤ v) :
    ell ((u:ℝ)/v) = level u v * log 2 -
      log (1-((v-u-2^level u v*u:ℕ):ℝ)/(v-u:ℕ)) := by
  have hp := (levels hu hv).2.1
  have hbu : u ≤ v := by omega
  have h1 : 0 < (u:ℝ) := by exact_mod_cast hu
  have h2 : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have h3 : 0 < (v:ℝ)-u := by linarith [show 3*(u:ℝ) ≤ v by exact_mod_cast hv]
  have h4 : 0 < (2:ℝ)^level u v*u/((v:ℝ)-u) := by positivity
  rw [Nat.cast_sub hp,Nat.cast_sub hbu,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show 1-((v:ℝ)-u-2^level u v*u)/(v-u) = 2^level u v*u/(v-u)
      by field_simp,
    ← Real.log_pow,← Real.log_div (by positivity) h4.ne',ell]
  congr 1
  field_simp
  ring

theorem scaled_bounds (hu : 0 < u) (hv : 3*u ≤ v) :
    (bot u v:ℝ) ≤ precision * ell ((u:ℝ)/v) ∧
      precision * ell ((u:ℝ)/v) ≤ top u v := by
  obtain ⟨_,h1,h2⟩ := levels hu hv
  rw [pow_succ] at h2
  have hh : 2*(v-u-2^level u v*u) ≤ v-u := by
    rw [mul_right_comm] at h2
    omega
  have hb := log_bound _ (v-u) (by omega) hh
  have hd := log_two
  rw [abs_le] at hd hb
  have hr := mul_le_mul_of_nonneg_left hd.1 (Nat.cast_nonneg (α:=ℝ) (level u v))
  have hs := mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg (α:=ℝ) (level u v))
  have he : allowance u v ≤ baseLog u v := by
    have ht := bot_pos hu hv
    unfold bot at ht
    omega
  rw [ell_scale hu hv,bot,top,Nat.cast_sub he,baseLog,allowance]
  push_cast
  constructor <;> linarith [hb.1,hb.2]

theorem fraction (hu : 0 < u) (hv : 3*u ≤ v) :
    (digits:ℝ) * density ((u:ℝ)/v) =
      (numerator u:ℝ) / (((v-2*u:ℕ):ℝ)^2 * (precision * ell ((u:ℝ)/v))) := by
  have h1 : (0:ℝ) < u := by exact_mod_cast hu
  have h2 : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have h3 : 0 < (v:ℝ) - 2*u := by linarith [show 3*(u:ℝ) ≤ v by exact_mod_cast hv]
  have hx := ell_pos (div_pos h1 h2) ((div_le_div_iff₀ h2 (by norm_num : (0:ℝ)<3)).mpr
    (by linarith [show 3*(u:ℝ) ≤ v by exact_mod_cast hv]))
  rw [density,numerator,Nat.cast_sub (by omega : 2*u ≤ v)]
  push_cast
  have hs : (0:ℝ) < precision := by norm_num [precision]
  field_simp
  ring

theorem estimate (u v : ℕ) (hv : 3*u ≤ v) :
    (lower u v:ℝ) ≤ digits * density ((u:ℝ)/v) ∧
    digits * density ((u:ℝ)/v) ≤ upper u v := by
  by_cases hu : u=0
  · simp [hu,lower,upper,numerator,density]
  have hu' : 0 < u := by omega
  have h1 : 0 < bot u v := bot_pos hu' hv
  have h2 : 0 < v-2*u := by omega
  have ht : 0 < top u v := by unfold top allowance; omega
  have he := scaled_bounds hu' hv
  have hh := (divide (numerator u) ((v-2*u)^2 * bot u v) (Nat.mul_pos (pow_pos h2 _) h1)).2
  have hl := (divide (numerator u) ((v-2*u)^2 * top u v) (Nat.mul_pos (pow_pos h2 _) ht)).1
  rw [Nat.cast_mul,Nat.cast_pow] at hh hl
  rw [fraction hu' hv,upper,if_neg hu,Nat.cast_add,Nat.cast_one]
  have hn : 0 < (precision:ℝ) * ell ((u:ℝ)/v) :=
    lt_of_lt_of_le (by exact_mod_cast h1 : (0:ℝ) < bot u v) he.1
  constructor
  · exact hl.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos
      (pow_pos (by exact_mod_cast h2 : (0:ℝ) < (↑(v-2*u:ℕ):ℝ)) _) hn)
      (mul_le_mul_of_nonneg_left he.2 (sq_nonneg _)))
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos
      (pow_pos (by exact_mod_cast h2 : (0:ℝ) < (↑(v-2*u:ℕ):ℝ)) _)
        (by exact_mod_cast h1 : (0:ℝ) < bot u v))
      (mul_le_mul_of_nonneg_left he.1 (sq_nonneg _))).trans hh

end Reversals.Numerics
end
