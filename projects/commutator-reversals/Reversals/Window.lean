import Reversals.Testing
import Reversals.ModFour
import Reversals.Experiment

/-! # The actual two reports from a finite window

W is the nonempty finite set of odd degrees in the window. Repeated
samples are allowed. The decision depends only on the two totals and
the sample size, even though its error is averaged on the space of
degree sequences.
-/

noncomputable section
namespace Reversals.Sampling
open Finset Experiment

variable {W : Finset ℕ}

def uniformLaw (h : W.Nonempty) : Law W where
  p _ := 1 / (W.card:ℝ)
  pos _ := by positivity
  total := by
    have hh := card_pos.mpr h
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)

def first (W : Finset ℕ) (x : W) := decide (ModFour.E (count x))
def second (W : Finset ℕ) (x : W) := decide (ModFour.F (count x))

def share (W : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] : ℝ :=
  ((W.filter fun n => q (count n)).card:ℝ)/W.card

theorem mean_eq (h : W.Nonempty) (q : ℕ → Prop) [DecidablePred q] :
    mean (uniformLaw h) (fun x : W => decide (q (count x))) = share W q := by
  simp only [mean,bit,decide_eq_true_eq,uniformLaw,mul_ite,mul_one,mul_zero]
  change (∑ x ∈ W.attach, if q (count x) then 1 / (W.card:ℝ) else 0) = _
  rw [Finset.sum_attach W (fun x => if q (count x) then 1 / (W.card:ℝ) else 0)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div,share]

theorem information (m : ℕ) (d : ℝ → ℝ → ℕ)
    (x y : Fin m → W)
    (he : ∀ i, count (x i) % 4 = count (y i) % 4) :
    reports (first W) (second W) m d x = reports (first W) (second W) m d y := by
  unfold reports freq first second bit ModFour.E ModFour.F
  simp only [he]

/-- Uniform in the window whenever the deterministic decoding condition holds. -/
theorem window_bound (h : W.Nonempty) {L c : ℝ} {m k : ℕ} (hL : 0 < L) (hc : 0 < c)
    (hm : 0 < m) (d : ℝ → ℝ → ℕ)
    (inv : ∀ u v, |u-share W ModFour.E| ≤ c/L^2 →
      |v-share W ModFour.F| ≤ c/L^2 → d u v = k) :
    loss (iid (uniformLaw h) m) (reports (first W) (second W) m d) k ≤
      (1/(2*c^2)) * ((m:ℝ)/L^4)⁻¹ := by
  apply fourth_upper hL hc hm
  unfold Robust first second
  rw [mean_eq h ModFour.E,mean_eq h ModFour.F]
  exact inv

end Reversals.Sampling
end
