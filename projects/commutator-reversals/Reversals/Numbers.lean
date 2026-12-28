import Reversals.Integral
import Reversals.Subsequences

/-! # Rounding the two limiting percentages

The bounds on the analytic constants below are unconditional. The final
interpretation as limit points of actual commutator frequencies still
requires the two estimates in Grid.Estimates.
-/

noncomputable section
namespace Reversals.Numerics
open Intensity Phase Real
set_option maxRecDepth 6000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem sum_mid : accumulate mid 640 = 122798052799 := by decide +kernel

theorem sum_pair : accumulate pair 640 = 245600716883 := by decide +kernel

theorem integral_bounds : 63957319/10^9 < Intensity.total ∧ Intensity.total < 63958521/10^9 := by
  have he := enclosure
  rw [sum_mid,sum_pair] at he
  norm_num [digits] at he
  constructor <;> linarith [he.1,he.2]

theorem bulk_bounds : 61954/10^6 < 1-exp (-Intensity.total) ∧ 1-exp (-Intensity.total) < 619563/10^7 := by
  have hl := log_bound 61954 1000000 (by decide) (by decide)
  have hh := log_bound 619563 10000000 (by decide) (by decide)
  rw [show series 61954 1000000 = 63956290663 by decide +kernel,abs_le] at hl
  rw [show series 619563 10000000 = 63958742571 by decide +kernel,abs_le] at hh
  norm_num [precision] at hl hh
  constructor
  · rw [lt_sub_comm]
    rw [← Real.exp_log (show (0:ℝ) < 1-61954/10^6 by norm_num),Real.exp_lt_exp]
    norm_num
    linarith [hl.1,hl.2,integral_bounds.1]
  rw [sub_lt_comm]
  rw [← Real.exp_log (show (0:ℝ) < 1-619563/10^7 by norm_num),Real.exp_lt_exp]
  norm_num
  linarith [hh.1,hh.2,integral_bounds.2]

theorem percentages :
    70965/10^6 < incidence 1 Intensity.total ∧ incidence 1 Intensity.total < 70968/10^6 ∧
    95747/10^6 < incidence (16/15) Intensity.total ∧ incidence (16/15) Intensity.total < 95750/10^6 := by
  rw [incidence_eq le_rfl,incidence_eq (by norm_num : (1:ℝ) ≤ 16/15),
    first_exact.1,first_exact.2.1]
  obtain ⟨hl,hh⟩ := bulk_bounds
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem limits {B : ℝ} (h : Grid.Estimates B Intensity.total) :
    ∃ l r : ℝ, 70965/10^6 < l ∧ l < 70968/10^6 ∧
      95747/10^6 < r ∧ r < 95750/10^6 ∧
      ∀ z, Grid.Accumulates Experiment.frequency z ↔ l ≤ z ∧ z ≤ r := by
  obtain ⟨hl,hl',hr,hr'⟩ := percentages
  exact ⟨_,_,hl,hl',hr,hr',Grid.incidence_interval h⟩

end Reversals.Numerics
end
