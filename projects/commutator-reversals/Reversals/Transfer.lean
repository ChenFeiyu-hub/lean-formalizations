import Reversals.ListBound
import Reversals.RareLimit

/-! # From inclusion probabilities to the law on a finite grid

For the analytic application the two reference arrays can be chosen at
locations bracketing an interval average, up to the vanishing slack. This
makes the input from real-variable estimates explicit. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Transfer
open Finset Filter Topology Inversion Trials

variable {α ι Ω : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

def event (U : Finset α) (ν : Finset α → ℝ) (f : Finset α → ℝ) :=
  ∑ T ∈ U.powerset, ν T * f T

def err (U : Finset α) (ν μ : Finset α → ℝ) (h : ℕ) :=
  (∑ k ∈ range (h+1), (2:ℝ)^k * D U ν μ k) + (2:ℝ)^(h+1) * factorialMass U μ h

theorem event_bound (U : Finset α) (ν μ : Finset α → ℝ) (h : ℕ)
    (hn : ∀ T ⊆ U, 0 ≤ ν T) (hm : ∀ T ⊆ U, 0 ≤ μ T)
    (f : Finset α → ℝ) {C : ℝ} (hf : ∀ T ⊆ U, |f T| ≤ C) :
    |event U ν f - event U μ f| ≤ C * err U ν μ h := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf ∅ (empty_subset U))
  rw [event,event,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (invert U ν μ h hn hm) hc)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro T ht
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf T (mem_powerset.mp ht)) (abs_nonneg _)

/-- Only the two extremal values of the reference laws are needed. -/
structure ArrayLimit (M : ℕ → Scheme Ω ι) (a : ι → ℝ) : Prop where
  independent : ∀ n, (M n).Independent
  means : ∀ i, Tendsto (fun n => (M n).mean i) atTop (𝓝 (a i))
  squares : Tendsto (fun n => (M n).cost) atTop (𝓝 0)

theorem interval_limit {a : ι → ℝ} {M₁ M₂ : ℕ → Scheme Ω ι}
    (h₁ : ArrayLimit M₁ a) (h₂ : ArrayLimit M₂ a)
    {ε p : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (t : ι → ℕ)
    (hlo : ∀ᶠ n in atTop, (M₁ n).prob (M₁ n).gaps t - ε n ≤ p n)
    (hhi : ∀ᶠ n in atTop, p n ≤ (M₂ n).prob (M₂ n).gaps t + ε n) :
    Tendsto p atTop (𝓝 (∏ i, Poisson.mass (a i) (t i))) := by
  have lo := (law M₁ a h₁.independent h₁.means h₁.squares t).sub he
  have hi := (law M₂ a h₂.independent h₂.means h₂.squares t).add he
  rw [sub_zero] at lo
  rw [add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi hlo hhi

/-- A list law need not itself be independent. Its inclusion errors through
a growing order and the comparison law's factorial tail are sufficient. -/
theorem grid_limit (U : ℕ → Finset α) (ν μ : ℕ → Finset α → ℝ) (h : ℕ → ℕ)
    (hn : ∀ n, ∀ T ⊆ U n, 0 ≤ ν n T) (hm : ∀ n, ∀ T ⊆ U n, 0 ≤ μ n T)
    (herr : Tendsto (fun n => err (U n) (ν n) (μ n) (h n)) atTop (𝓝 0))
    (decode : ℕ → Finset α → ι → ℕ) (t : ι → ℕ)
    {a : ι → ℝ} {M₁ M₂ : ℕ → Scheme Ω ι}
    (h₁ : ArrayLimit M₁ a) (h₂ : ArrayLimit M₂ a)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hlo : ∀ᶠ n in atTop, (M₁ n).prob (M₁ n).gaps t - ε n ≤
      event (U n) (μ n) (fun T => if decode n T = t then 1 else 0))
    (hhi : ∀ᶠ n in atTop, event (U n) (μ n) (fun T => if decode n T = t then 1 else 0)
      ≤ (M₂ n).prob (M₂ n).gaps t + ε n) :
    Tendsto (fun n => event (U n) (ν n) (fun T => if decode n T = t then 1 else 0))
      atTop (𝓝 (∏ i, Poisson.mass (a i) (t i))) := by
  have hp := interval_limit (p:=fun n => event (U n) (μ n)
    (fun T => if decode n T = t then 1 else 0)) h₁ h₂ he t hlo hhi
  apply transport hp herr
  intro n
  simpa only [one_mul] using event_bound (U n) (ν n) (μ n) (h n) (hn n) (hm n)
      (fun T => if decode n T = t then 1 else 0) (C:=1) (fun T _ => by by_cases hT : decode n T = t <;> simp [hT])

end Reversals.Transfer
end
