import Reversals.Marks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The intensity and the coefficient of the second difference

Everything here is a real-variable identity, independent of the choice
of a sequence of permutations or the distribution of the centres.
-/

noncomputable section
namespace Reversals.Intensity
open Filter Set MeasureTheory Topology Real
set_option maxHeartbeats 2400000

def z (v : ℝ) := v/(1-v)
def rho (v : ℝ) := z v ^ 2
def ell (v : ℝ) := log ((1-v)/v)
def density (v : ℝ) := v^2/((1-2*v)^2 * ell v)
def total := ∫ v in (0:ℝ)..1/3, density v
def beta (v : ℝ) := 2*v^3*(1-v)*ell v/(1-2*v)^2
def marked (v : ℝ) (k : ℕ) := density v * Signed.weight (rho v) k

variable {v : ℝ}

theorem log_lb (hv : 0 < v) (hb : v ≤ 1/3) : log 2 ≤ ell v :=
  log_le_log (by norm_num) ((le_div_iff₀ hv).mpr (by linarith))

theorem ell_pos (hv : 0 < v) (hb : v ≤ 1/3) : 0 < ell v :=
  lt_of_lt_of_le (log_pos (by norm_num)) (log_lb hv hb)

theorem positive (hv : 0 < v) (hb : v ≤ 1/3) : 0 < density v := by
  have hs : 0 < 1-2*v := by linarith
  exact div_pos (by positivity) (mul_pos (by positivity) (ell_pos hv hb))

theorem bound (hv : 0 ≤ v) (hb : v ≤ 1/3) :
    0 ≤ density v ∧ density v ≤ v^2/((1/3)^2*log 2) := by
  rcases hv.eq_or_lt with h|h
  · simp [← h,density]
  refine ⟨(positive h hb).le,div_le_div_of_nonneg_left (sq_nonneg _) ?_ ?_⟩
  · exact mul_pos (by norm_num) (log_pos (by norm_num))
  · have h1 : (1/3:ℝ)^2 ≤ (1-2*v)^2 := by nlinarith
    exact mul_le_mul h1 (log_lb h hb) (log_pos (by norm_num)).le (sq_nonneg _)

theorem density_continuous : ContinuousOn density (Icc 0 (1/3)) := by
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · subst x
    have ht : Tendsto (fun v : ℝ => v^2/((1/3)^2*log 2)) (𝓝[Icc 0 (1/3)] 0) (𝓝 0) := by
      have hc : Continuous (fun v : ℝ => v^2/((1/3)^2*log 2)) := by fun_prop
      simpa only [ContinuousWithinAt, zero_pow (by decide : 2 ≠ 0), zero_div] using
        hc.continuousWithinAt (x:=0) (s:=Icc 0 (1/3))
    have he : density 0 = 0 := by simp [density]
    rw [ContinuousWithinAt,he]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [self_mem_nhdsWithin] with v hv using (bound hv.1 hv.2).1
    · filter_upwards [self_mem_nhdsWithin] with v hv using (bound hv.1 hv.2).2
  have hs : 0 < 1-2*x := by linarith [hx.2]
  have hf : 0 < (1-x)/x := div_pos (by linarith) h
  have hl : ContinuousAt ell x := by
    unfold ell
    exact (continuousAt_const.sub continuousAt_id |>.div continuousAt_id h.ne').log hf.ne'
  exact ((continuousAt_id.pow 2).div
    ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id) |>.pow 2).mul hl)
    (mul_pos (sq_pos_of_pos hs) (ell_pos h hx.2)).ne').continuousWithinAt

theorem total_pos : 0 < total := by
  apply intervalIntegral.integral_pos (by norm_num) density_continuous
  · exact fun _ h => (positive h.1 h.2).le
  · exact ⟨1/3,⟨by norm_num,le_rfl⟩,positive (by norm_num) le_rfl⟩

theorem normalized (hv : 0 < v) (hb : v ≤ 1/3) :
    HasSum (marked v) (density v) := by
  obtain ⟨hp,hl⟩ := Signed.geometry hv hb
  simpa only [mul_one,marked] using
    (Signed.sum_weights hp.le (by linarith)).mul_left (density v)

def aux (v : ℝ) := v^2/(1-2*v)
def primitive (v : ℝ) := (aux v)^3/3
def product (v : ℝ) := 2*v^5*(1-v)/(1-2*v)^4

theorem product_eq (hv : 0 ≤ v) (hb : v ≤ 1/3) :
    density v * beta v = product v := by
  rcases hv.eq_or_lt with h|h
  · simp [← h,density,product]
  have he := (ell_pos h hb).ne'
  have hs : 0 < 1-2*v := by linarith
  unfold density beta product
  field_simp
  ring

theorem primitive_deriv (hb : v ≤ 1/3) : HasDerivAt primitive (product v) v := by
  have hs : 0 < 1-2*v := by linarith
  have hd := hasDerivAt_id' v
  have he := ((((hd.pow 2).div ((hd.const_mul 2).const_sub 1) hs.ne').pow 3).div_const 3)
  convert he using 1
  unfold product
  norm_num
  field_simp
  ring

theorem product_integral : (∫ v in (0:ℝ)..1/3, density v * beta v) = 1/81 := by
  have hi : uIcc (0:ℝ) (1/3) = Icc 0 (1/3) := uIcc_of_le (by norm_num)
  have hp : ContinuousOn product (uIcc 0 (1/3)) := by
    rw [hi]
    intro x hx
    have hs : 0 < 1-2*x := by linarith [hx.2]
    have h : ContinuousAt product x := by
      unfold product
      fun_prop (disch := positivity)
    exact h.continuousWithinAt
  have eq : EqOn (fun v => density v * beta v) product (uIcc 0 (1/3)) := by
    rw [hi]
    exact fun _ h => product_eq h.1 h.2
  have hd (x : ℝ) (hx : x ∈ uIcc 0 (1/3)) : HasDerivAt primitive (product x) x := by
    rw [hi] at hx
    exact primitive_deriv hx.2
  rw [intervalIntegral.integral_congr eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hp.intervalIntegrable]
  norm_num [primitive,aux]

theorem coefficient : (∫ v in (0:ℝ)..1/3, density v * beta v)/2 = 1/162 := by
  rw [product_integral]
  norm_num

theorem endpoint : beta (1/3) = 4*log 2 / 9 := by norm_num [beta,ell]; ring

end Reversals.Intensity
end
