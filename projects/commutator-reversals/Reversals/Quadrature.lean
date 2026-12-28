import Reversals.Mesh
import Mathlib.Analysis.Convex.Deriv

/-! # Convexity bounds for numerical integration

Reflect an integration cell about its midpoint. Convexity gives both
bounds pointwise for the sum of the two reflected values. No derivative
at zero is needed.
-/

noncomputable section
namespace Reversals.Intensity
open Filter Set MeasureTheory Real
set_option maxHeartbeats 1800000

def rate (v : ℝ) :=
  2*v / ((1-2*v)^3 * ell v) + v / ((1-v)*(1-2*v)^2 * ell v^2)

theorem density_derivative {v : ℝ} (h : 0 < v) (hb : v ≤ 1/3) :
    HasDerivAt density (rate v) v := by
  have hp := ell_pos h hb
  have hz : 0 < 1-2*v := by linarith
  have hu : 0 < 1-v := by linarith
  have hd := hasDerivAt_id' v
  convert (hd.pow 2).div ((((hd.const_mul 2).const_sub 1).pow 2).mul
    (ell_deriv h hb)) (by positivity) using 1
  unfold rate
  norm_num
  field_simp
  ring

theorem rate_mono {u v : ℝ} (hu : 0 < u) (hv : v ≤ 1/3) (hl : u ≤ v) :
    rate u ≤ rate v := by
  have hp := hu.trans_le hl
  have hv' : 0 < 1-2*v := by linarith
  have hv'' : 0 < 1-v := by linarith
  have he := ell_pos hp hv
  have he' := ell_pos hu (hl.trans hv)
  have ha : ell v ≤ ell u := by
    apply Real.log_le_log (div_pos hv'' hp)
    rw [div_le_div_iff₀ hp hu]
    nlinarith
  have hs (m : ℕ) : (1-2*v)^m ≤ (1-2*u)^m :=
    pow_le_pow_left₀ hv'.le (by linarith) m
  have hm : 0 < 1-2*u := by linarith
  have hm' : 0 < 1-u := by linarith
  unfold rate
  apply add_le_add
  · exact div_le_div₀ (by positivity) (by linarith) (by positivity)
      (mul_le_mul (hs 3) ha he.le (by positivity))
  · exact div_le_div₀ hp.le hl (by positivity)
      (mul_le_mul (mul_le_mul (by linarith : 1-v ≤ 1-u) (hs 2) (sq_nonneg _)
        (by linarith)) (pow_le_pow_left₀ he.le ha 2) (sq_nonneg _) (by positivity))

theorem density_convex : ConvexOn ℝ (Icc 0 (1/3)) density := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) density_continuous
  · rw [interior_Icc]
    exact fun _ h => (density_derivative h.1 h.2.le).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro u hu v hv h
  rw [(density_derivative hu.1 hu.2.le).deriv,(density_derivative hv.1 hv.2.le).deriv]
  exact rate_mono hu.1 hv.2.le h

variable {a b x : ℝ}

theorem reflected (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/3) (hx : x ∈ Icc a b) :
    2 * density ((a+b)/2) ≤ density x + density (a+b-x) ∧
    density x + density (a+b-x) ≤ density a + density b := by
  have h1 : x ∈ Icc 0 (1/3:ℝ) := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have h2 : a+b-x ∈ Icc 0 (1/3:ℝ) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h3 : a ∈ Icc 0 (1/3:ℝ) := ⟨ha,hab.le.trans hb⟩
  have h4 : b ∈ Icc 0 (1/3:ℝ) := ⟨ha.trans hab.le,hb⟩
  constructor
  · have h := density_convex.2 h1 h2 (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show (1/2)*x+1/2*(a+b-x) = (a+b)/2 by ring] at h
    linarith
  let t := (x-a)/(b-a)
  have hp : 0 < b-a := by linarith
  have h5 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hp.le
  have h6 : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith [hx.2]))
  have h7 := density_convex.2 h3 h4 h6 h5 (by ring)
  have h8 := density_convex.2 h3 h4 h5 h6 (by ring)
  have he : (1-t)*a+t*b = x := by unfold t; field_simp; ring
  have he' : t*a+(1-t)*b = a+b-x := by linarith
  simp only [smul_eq_mul,he,he'] at h7 h8
  linarith

theorem cell (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/3) :
    (b-a)*density ((a+b)/2) ≤ (∫ x in a..b, density x) ∧
    (∫ x in a..b, density x) ≤ (b-a)*(density a+density b)/2 := by
  have hg : MapsTo (fun x => a+b-x) (Icc a b) (Icc 0 (1/3:ℝ)) :=
    fun _ hx => ⟨by dsimp; linarith [hx.2],by dsimp; linarith [hx.1]⟩
  have hf : IntervalIntegrable density volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact density_continuous.mono (Icc_subset_Icc ha hb)
  have hf' : IntervalIntegrable (fun x => density (a+b-x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact density_continuous.comp (continuous_const.sub continuous_id).continuousOn hg
  have h1 := intervalIntegral.integral_mono_on hab.le
    (intervalIntegrable_const (c:=2*density ((a+b)/2))) (hf.add hf')
    (fun _ hx => (reflected ha hab hb hx).1)
  have h2 := intervalIntegral.integral_mono_on hab.le (hf.add hf')
    (intervalIntegrable_const (c:=density a+density b)) (fun _ hx => (reflected ha hab hb hx).2)
  simp only [Pi.add_apply,intervalIntegral.integral_add hf hf',
    intervalIntegral.integral_comp_sub_left,add_sub_cancel_right,add_sub_cancel_left,
    intervalIntegral.integral_const,smul_eq_mul] at h1 h2
  constructor <;> linarith

end Reversals.Intensity
end
