import Reversals.Sieve

/-! # Joint cell counts

The induction fixes one exact count at a time. Multiplying by the other
coordinates' binomial weights preserves positivity, so the scalar sieve
works for any finite number of cells. The theorem also allows weights
restricting the sample to an auxiliary event. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Poisson
open Filter Topology Finset

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

def test (J : Finset ι) (t k v : ι → ℕ) (i : ι) :=
  if i ∈ J then point (t i) (v i) else basis (k i) (v i)

def limitTest (J : Finset ι) (t k : ι → ℕ) (a : ι → ℝ) (i : ι) :=
  if i ∈ J then mass (a i) (t i) else term (a i) (k i)

omit [Fintype ι] in
theorem test_nonneg (J : Finset ι) (t k v : ι → ℕ) (i : ι) :
    0 ≤ test J t k v i := by
  unfold test
  split
  · exact point_nonneg _ _
  · exact basis_nonneg _ _

theorem peel {i : ι} {J : Finset ι} (hi : i ∉ J) (t k v : ι → ℕ) (d : ℕ) :
    (∏ j, test J t (Function.update k i d) v j) =
     (∏ j ∈ univ.erase i, test J t k v j) * basis d (v i) := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · refine prod_congr rfl ?_
    intro j hj
    simp only [test,Function.update_of_ne (mem_erase.mp hj).1]
  · simp [test,hi]

theorem peel_limit {i : ι} {J : Finset ι} (hi : i ∉ J) (t k : ι → ℕ) (a : ι → ℝ) (d : ℕ) :
    (∏ j, limitTest J t (Function.update k i d) a j) =
     (∏ j ∈ univ.erase i, limitTest J t k a j) * term (a i) d := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · refine prod_congr rfl ?_
    intro j hj
    simp only [limitTest,Function.update_of_ne (mem_erase.mp hj).1]
  · simp [limitTest,hi]

theorem fix_coordinate (i : ι) (J : Finset ι) (t k v : ι → ℕ) :
    (∏ j, test (insert i J) t k v j) =
     (∏ j ∈ univ.erase i, test J t k v j) * point (t i) (v i) := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · refine prod_congr rfl ?_
    intro j hj
    simp [test,(mem_erase.mp hj).1]
  · simp [test]

theorem fix_limit (i : ι) (J : Finset ι) (t k : ι → ℕ) (a : ι → ℝ) :
    (∏ j, limitTest (insert i J) t k a j) =
     (∏ j ∈ univ.erase i, limitTest J t k a j) * mass (a i) (t i) := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · refine prod_congr rfl ?_
    intro j hj
    simp [limitTest,(mem_erase.mp hj).1]
  · simp [limitTest]

variable (S : ℕ → Finset Ω) (w : ℕ → Ω → ℝ) (v : ℕ → Ω → ι → ℕ)
    (a : ι → ℝ) (b : ℝ)

/-- Mixed binomial moments, including order zero. The factor b is the
limiting mass of the sample restriction. -/
def Moments : Prop :=
  ∀ k : ι → ℕ, Tendsto
    (fun N => ∑ u ∈ S N, w N u * ∏ i, basis (k i) (v N u i))
    atTop (𝓝 (b * ∏ i, term (a i) (k i)))

theorem partial_law (hw : ∀ N, ∀ u ∈ S N, 0 ≤ w N u) (h : Moments S w v a b)
    (t : ι → ℕ) (J : Finset ι) (k : ι → ℕ) :
    Tendsto (fun N => ∑ u ∈ S N, w N u * ∏ i, test J t k (v N u) i) atTop
      (𝓝 (b * ∏ i, limitTest J t k a i)) := by
  induction J using Finset.induction_on generalizing k with
  | empty => simpa [test,limitTest] using h k
  | @insert i J hi ih =>
    let w' := fun N u => w N u * ∏ j ∈ univ.erase i, test J t k (v N u) j
    let b' := b * ∏ j ∈ univ.erase i, limitTest J t k a j
    have hw' (N) (u : Ω) (hu : u ∈ S N) : 0 ≤ w' N u :=
      mul_nonneg (hw N u hu) (prod_nonneg fun j _ => test_nonneg _ _ _ _ j)
    have h' (d : ℕ) : Tendsto (average S w' (fun N u => v N u i) (basis d)) atTop
        (𝓝 (b' * term (a i) d)) := by
      delta average
      simpa only [w',b',peel hi,peel_limit hi,mul_assoc] using
        ih (Function.update k i d)
    have hh := scalar S w' (fun N u => v N u i) hw' h' (t i)
    change Tendsto (fun N => ∑ u ∈ S N, w' N u * point (t i) (v N u i)) atTop
      (𝓝 (b' * mass (a i) (t i))) at hh
    simpa only [w',b',fix_coordinate,fix_limit,mul_assoc] using hh

omit [DecidableEq ι] in
theorem point_product (t x : ι → ℕ) :
    (∏ i, point (t i) (x i)) = if x = t then (1:ℝ) else 0 := by
  split
  · next e => subst x; simp [point]
  · next ne =>
    have h : ∃ i, x i ≠ t i := not_forall.mp (fun hall => ne (funext hall))
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [point,hi])

/-- Joint point probabilities converge to a product of Poisson masses.
No independence in the finite samples is required. -/
theorem joint (hw : ∀ N, ∀ u ∈ S N, 0 ≤ w N u) (h : Moments S w v a b)
    (t : ι → ℕ) :
    Tendsto (fun N => ∑ u ∈ S N, if v N u = t then w N u else 0) atTop
      (𝓝 (b * ∏ i, mass (a i) (t i))) := by
  have he := partial_law S w v a b hw h t univ (fun _ => 0)
  simp only [test,limitTest,mem_univ,↓reduceIte,point_product,mul_ite,mul_one,mul_zero] at he
  exact he

theorem void_law (hw : ∀ N, ∀ u ∈ S N, 0 ≤ w N u) (h : Moments S w v a b) :
    Tendsto (fun N => ∑ u ∈ S N, if v N u = (fun _ => 0) then w N u else 0) atTop
      (𝓝 (b * Real.exp (-(∑ i, a i)))) := by
  simpa only [mass_zero,← Real.exp_sum,sum_neg_distrib] using joint S w v a b hw h (fun _ => 0)

end Reversals.Poisson
end
