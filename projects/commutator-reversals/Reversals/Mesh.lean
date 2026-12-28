import Reversals.Intensity

/-! # From gap widths to the density and the critical mirror cutoff -/

noncomputable section
namespace Reversals.Intensity
open Real Signed
set_option maxHeartbeats 2800000

def d (L v : ℝ) := 1 + (L-log 2 + 2*log (1-z v))/ell v
def Dstar (L v : ℝ) := (1+z v) * (d L v-1-2*z v/(1-z v))
def width (L v : ℝ) := 2*v*(z v)^2 / ((1-z v)^2 * Dstar L v)
def correction (v : ℝ) := log 2-2*log (1-z v)+2*z v*ell v/(1-z v)

variable {v : ℝ}
theorem z_bounds (hv : 0 < v) (hb : v ≤ 1/3) : 0 < z v ∧ z v ≤ 1/2 := by
  have h : 0 < 1-v := by linarith
  exact ⟨div_pos hv h,(div_le_iff₀ h).mpr (by linarith)⟩

theorem z_diff (hb : v ≤ 1/3) :
    1-z v = (1-2*v)/(1-v) ∧ 1+z v = 1/(1-v) := by
  have h : 0 < 1-v := by linarith
  unfold z
  constructor <;> field_simp
  ring

theorem z_deriv (hb : v ≤ 1/3) : HasDerivAt z (1/(1-v)^2) v := by
  have h : 0 < 1-v := by linarith
  have hd := hasDerivAt_id' v
  convert hd.div (hd.const_sub 1) h.ne' using 1
  ring

theorem ell_deriv (hv : 0 < v) (hb : v ≤ 1/3) :
    HasDerivAt ell (-1/(v*(1-v))) v := by
  have h : 0 < 1-v := by linarith
  have hd := hasDerivAt_id' v
  convert (((hd.const_sub 1).div hd hv.ne').log (div_pos h hv).ne') using 1
  field_simp
  ring

theorem gap_deriv (hv : 0 < v) (hb : v ≤ 1/3) (L : ℝ) :
    HasDerivAt (d L) (Dstar L v/(v*ell v)) v := by
  have h : 0 < 1-v := by linarith
  have ht : 0 < 1-z v := by linarith [(z_bounds hv hb).2]
  have he := ell_pos hv hb
  have hd := (((((z_deriv hb).const_sub 1).log ht.ne').const_mul 2).const_add
    (L-log 2)).div (ell_deriv hv hb) he.ne'
  convert hd.const_add 1 using 1
  rw [Dstar,d,(z_diff hb).2,show 2*z v = 2*(v/(1-v)) by rfl]
  field_simp
  ring

theorem mesh (hv : 0 < v) (hb : v ≤ 1/3) (L : ℝ) (hD : Dstar L v ≠ 0) :
    (width L v/2) * deriv (d L) v = density v := by
  have h : 0 < 1-v := by linarith
  have ht : 0 < 1-2*v := by linarith
  have he := ell_pos hv hb
  rw [(gap_deriv hv hb L).deriv,width,(z_diff hb).1,density,z]
  field_simp
  ring

theorem identity (hv : 0 < v) (hb : v ≤ 1/3) (L : ℝ) :
    (1-v)*ell v*Dstar L v = L-correction v := by
  have h : 0 < 1-v := by linarith
  have ht : 0 < 1-z v := by linarith [(z_bounds hv hb).2]
  have he := ell_pos hv hb
  rw [Dstar,correction,(z_diff hb).2,d]
  field_simp
  ring

theorem width_beta (hv : 0 < v) (hb : v ≤ 1/3) (L : ℝ) (hD : Dstar L v ≠ 0) :
    width L v = beta v/(L-correction v) := by
  have h : 0 < 1-v := by linarith
  have ht : 0 < 1-2*v := by linarith
  have he := ell_pos hv hb
  rw [← identity hv hb,width,(z_diff hb).1,beta,z]
  field_simp
  ring

def scale (v : ℝ) := (1-z v)^2/2
def mirror (v x : ℝ) := rho v/(2*ell v*(1-2*rho v*x))

theorem mirror_origin (hv : 0 < v) (hb : v ≤ 1/3) :
    mirror v 0 / scale v = density v := by
  have h : 0 < 1-v := by linarith
  have ht : 0 < 1-2*v := by linarith
  have he := ell_pos hv hb
  rw [mirror,scale,(z_diff hb).1,rho,z,density,mul_zero,sub_zero]
  field_simp
  ring

theorem mirror_error (hv : 0 < v) (hb : v ≤ 1/3) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ mirror v x / scale v - density v ∧
      mirror v x / scale v - density v ≤ density v * x := by
  have hg := geometry hv hb
  have hr : 0 < rho v := hg.1
  have hr' : rho v ≤ 1/4 := hg.2
  have hi : 0 < 1-2*rho v*x := by nlinarith
  have he := ell_pos hv hb
  have hs : 0 < scale v := by
    have : 0 < 1-z v := by linarith [(z_bounds hv hb).2]
    exact div_pos (by positivity) (by norm_num)
  have ht : mirror v x / scale v = density v / (1-2*rho v*x) := by
    rw [← mirror_origin hv hb,mirror,mirror,mul_zero,sub_zero]
    field_simp
    left
    ring
  rw [ht,div_sub' hi.ne']
  have h0 := positive hv hb
  have hu : 2*rho v ≤ 1-2*rho v*x := by nlinarith
  constructor
  · exact div_nonneg (by nlinarith [mul_nonneg (mul_nonneg hr.le hx) h0.le]) hi.le
  · rw [div_le_iff₀ hi]
    nlinarith [mul_le_mul_of_nonneg_left hu (mul_nonneg h0.le hx)]

theorem critical_identity {ρ : ℝ} (hp : 0 < ρ) (N u : ℝ) (k h : ℕ) :
    N * encode ρ k u =
      (N*ρ^h) * ρ^((k:ℤ)-h) * (1-(1-ρ)*u) := by
  rw [zpow_sub₀ hp.ne',zpow_natCast,zpow_natCast,encode]
  field_simp
  ring

theorem cutoff {ρ u : ℝ} (hp : 0 < ρ) (hl : ρ < 1) (hu : 0 < u) (hu' : u < 1)
    {N : ℝ} (hN : 0 < N) (i h k : ℕ) :
    (i+2+2*k ≤ i+(2*h+1) ↔ N*ρ^h < N*encode ρ k u) ∧
    (i+(2*h+1) < i+2+2*k ↔ N*encode ρ k u < N*ρ^h) := by
  have hg := (shell_encode (k:=k) hp hl).mpr ⟨hu,hu'⟩
  rw [mul_lt_mul_left hN,mul_lt_mul_left hN]
  by_cases hk : k<h
  · have e := lt_of_le_of_lt (pow_le_pow_of_le_one hp.le hl.le (show k+1 ≤ h by omega)) hg.1
    exact ⟨iff_of_true (by omega) e,iff_of_false (by omega) (not_lt.mpr e.le)⟩
  have e := lt_of_lt_of_le hg.2 (pow_le_pow_of_le_one hp.le hl.le (by omega : h ≤ k))
  exact ⟨iff_of_false (by omega) (not_lt.mpr e.le),iff_of_true (by omega) e⟩

end Reversals.Intensity
end
