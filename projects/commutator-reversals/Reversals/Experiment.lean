import Reversals.PhaseLaw
import Reversals.Model

/-! # The actual finite experiment and the input to the probabilistic limit

The empirical distribution uses the odd degrees, including those for
which the index set is empty. Both strict comparisons use the score of
a single permutation, as in Reversals.Scan.score_realized.
-/

noncomputable section
namespace Reversals.Experiment
open Scan Finset Filter Topology Poisson

abbrev Label := ℕ × ℕ × ℕ

def target (n i d : ℕ) : Triple := ⟨i,i+d,n-(2*i+d)⟩

def Success (n i d k : ℕ) : Prop :=
  2 ≤ i ∧ i%2=0 ∧ 0 < d ∧ d%2=1 ∧ Hit (score n) n (target n i d) k

open Classical in
def hits (n : ℕ) : Finset Label :=
  ((range n) ×ˢ (range n) ×ˢ (range n)).filter fun a =>
    Success n a.1 a.2.1 a.2.2

theorem exact_indices (n i d k : ℕ) : (i,d,k) ∈ hits n ↔ Success n i d k := by
  classical
  rw [hits,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  simp only [mem_product,mem_range]
  simp only [Success,Hit,target] at h
  omega

theorem legal {n i d k : ℕ} (h : Success n i d k) :
    Admissible n 0 2 (target n i d) ∧
    Admissible n 0 2 (repeated n (i+d+1+2*k)) ∧
    Admissible n 0 2 (repeated n (i+d+1+2*k+2)) := by
  simp only [Success,Hit,target] at h
  simp only [Admissible,target,repeated]
  omega

theorem common_prefix {n i d k : ℕ} (h : Success n i d k) :
    let t := partition (legal h).1
    let u := partition (legal h).2.1
    let v := partition (legal h).2.2
    Detect.First t u i ∧ Detect.First t v i ∧
      ∀ a < i+d+1+2*k, (m t a : ℤ)-m u a = (m t a : ℤ)-m v a := by
  have ⟨ht,hu,hv⟩ := legal h
  exact ⟨first_difference ht hu (by simp only [repeated,target]; omega),
    first_difference ht hv (by simp only [repeated,target]; omega),
    aligned_prefix ht hu hv (by simp only [repeated]; omega)⟩

def count (n : ℕ) := (hits n).card
def boundary (B : ℝ) (n : ℕ) := ((hits n).filter fun a =>
  (n:ℝ)-3*a.1 ≤ B*Real.log n).card
def bulk (B : ℝ) (n : ℕ) := ((hits n).filter fun a =>
  B*Real.log n < (n:ℝ)-3*a.1).card

theorem split_count (B : ℝ) (n : ℕ) : boundary B n + bulk B n = count n := by
  have e (s : Finset Label) : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
  unfold boundary bulk count
  rw [e,e,e,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | linarith

def odds (x : ℕ) := (range (x+1)).filter (fun n => n%2=1)
def atom (x : ℕ) : ℝ := 1/(odds x).card
def histogram (x t : ℕ) := ∑ n ∈ odds x, atom x * point t (count n)
def frequency (x : ℕ) := ∑ n ∈ odds x, if 0 < count n then atom x else 0

theorem atom_nonneg (x : ℕ) : 0 ≤ atom x := by unfold atom; positivity

theorem normalized {x : ℕ} (hx : 1 ≤ x) : (∑ _ ∈ odds x, atom x) = 1 := by
  have hp : 0 < (odds x).card := card_pos.mpr ⟨1, by simp [odds]; omega⟩
  simp only [sum_const,nsmul_eq_mul,atom]
  exact mul_one_div_cancel (by positivity)

theorem frequency_eq {x : ℕ} (hx : 1 ≤ x) : frequency x = 1-histogram x 0 := by
  rw [eq_sub_iff_add_eq,frequency,histogram,← sum_add_distrib,← normalized hx]
  apply sum_congr rfl
  intro n _
  by_cases h : count n = 0
  · simp [point,h]
  simp [point,h,Nat.pos_of_ne_zero h]

variable {X Y : ℕ → ℕ} {B C y a : ℝ}

def restrict (B : ℝ) (X : ℕ → ℕ) (j N n : ℕ) : ℝ :=
  if boundary B n = j then atom (X N) else 0

/-- Explicit analytic input. The k=0 condition already includes convergence
of the boundary probabilities. There is no finite independence premise. -/
def Input (X : ℕ → ℕ) (B y a : ℝ) : Prop :=
  ∀ j k, Tendsto (average (fun N => odds (X N)) (restrict B X j)
    (fun _ n => bulk B n) (basis k)) atTop (𝓝 (Phase.weight y j * term a k))

theorem joint (h : Input X B y a) (j r : ℕ) :
    Tendsto (average (fun N => odds (X N)) (restrict B X j) (fun _ n => bulk B n)
      (point r)) atTop (𝓝 (Phase.weight y j * mass a r)) := by
  apply scalar _ _ _ _ (h j)
  intro N n _
  unfold restrict
  split
  · exact atom_nonneg _
  · exact le_rfl

theorem convolution (N t : ℕ) (X : ℕ → ℕ) (B : ℝ) :
    histogram (X N) t =
    ∑ j ∈ range (t+1), average (fun N => odds (X N)) (restrict B X j)
      (fun _ n => bulk B n) (point (t-j)) N := by
  unfold histogram average
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp only [restrict,ite_mul,zero_mul,sum_ite_eq,mem_range]
  have hc := split_count B n
  unfold point
  split_ifs <;> first | rfl | omega | simp

/-- From the stated moment estimates to the full count law. -/
theorem count_limit (h : Input X B y a) (t : ℕ) :
    Tendsto (fun N => histogram (X N) t) atTop
      (𝓝 (∑ j ∈ range (t+1), Phase.weight y j * mass a (t-j))) := by
  simp_rw [convolution (X:=X) (B:=B)]
  exact tendsto_finset_sum _ (fun j _ => joint h j (t-j))

theorem incidence_limit (hx : Tendsto X atTop atTop) (h : Input X B y a) :
    Tendsto (fun N => frequency (X N)) atTop (𝓝 (Phase.incidence y a)) := by
  have hl := (count_limit h 0).const_sub 1
  simp only [Nat.zero_add,sum_range_one,Nat.sub_zero] at hl
  apply hl.congr'
  filter_upwards [tendsto_atTop.mp hx 1] with N hn
  exact (frequency_eq hn).symm

/-- Two distinct subsequential incidences rule out a single cutoff limit. -/
theorem oscillation (hx : Tendsto X atTop atTop) (hy : Tendsto Y atTop atTop)
    (h : Input X B 1 a) (g : Input Y C (16/15) a) :
    ¬ ∃ p, Tendsto frequency atTop (𝓝 p) := by
  rintro ⟨p,hp⟩
  have hh := tendsto_nhds_unique (incidence_limit hx h) (hp.comp hx)
  have hg := tendsto_nhds_unique (incidence_limit hy g) (hp.comp hy)
  exact (Phase.extremes le_rfl (by norm_num) a).2.2.ne (hh.trans hg.symm)

end Reversals.Experiment
end
