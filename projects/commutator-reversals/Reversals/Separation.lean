import Reversals.ModFour

/-! # Separation of the two directions in the reading plane

For a signed perturbation of total mass zero, (x,y) are the real and
imaginary parts of its generating function at I. Its two readings
are ((x+y)/2,(y-x)/2). The minimax distance here concerns a single
template. The error estimates for fitting the templates are analytic
inputs in the paper.
-/

noncomputable section
namespace Reversals.ModFour
open Complex
set_option maxHeartbeats 1200000
abbrev Plane := ℝ × ℝ

def delta (p : ℂ) : Plane := ((p.re+p.im)/2,(p.im-p.re)/2)
def phase (p : ℂ) := delta ((I-1)*p)
def drift (p : ℂ) := delta ((I-1)^2*p)
def det (x y : Plane) := x.1*y.2-x.2*y.1
def size (x : Plane) := |x.1|+|x.2|
def dist (x y : Plane) := |det x y| / size x

theorem perturb (a b : ℝ) : delta (a-b+((a:ℂ)+b)*I) = (a,b) := by
  ext <;> simp [delta]

theorem phase_eq (p : ℂ) : phase p = (-p.im,p.re) := by
  ext <;> simp [phase,delta] <;> ring

theorem drift_eq (p : ℂ) : drift p = (p.im-p.re,-p.re-p.im) := by
  ext <;> simp [drift,delta,pow_two] <;> ring

theorem determinant (p : ℂ) : det (phase p) (drift p) = normSq p := by
  rw [phase_eq,drift_eq]
  simp only [det,normSq_apply]
  ring

theorem independent (p : ℂ) (hp : p ≠ 0) {a b : ℝ}
    (h1 : a*(phase p).1+b*(drift p).1 = 0)
    (h2 : a*(phase p).2+b*(drift p).2 = 0) : a=0 ∧ b=0 := by
  have hd : det (phase p) (drift p) ≠ 0 := by rw [determinant]; exact (normSq_pos.mpr hp).ne'
  constructor
  · apply mul_right_cancel₀ hd
    unfold det
    linear_combination (drift p).2*h1 - (drift p).1*h2
  · apply mul_right_cancel₀ hd
    unfold det
    linear_combination (phase p).1*h2 - (phase p).2*h1

theorem phase_nonzero (p : ℂ) (hp : p ≠ 0) : 0 < size (phase p) := by
  rw [phase_eq]
  simp only [size,abs_neg]
  by_cases h : p.im = 0
  · have hr : p.re ≠ 0 := fun e => hp (Complex.ext e h)
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hr)
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)

def residual (x y : Plane) (c : ℝ) := max |y.1-c*x.1| |y.2-c*x.2|

theorem residual_lower (x y : Plane) (h : 0 < size x) (c : ℝ) :
    dist x y ≤ residual x y c := by
  rw [dist,div_le_iff₀ h]
  have e : det x y = x.1*(y.2-c*x.2) - x.2*(y.1-c*x.1) := by unfold det; ring
  rw [e,size,mul_comm (residual x y c),add_mul]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))

private def sgn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1
private theorem sgn_abs (t : ℝ) : |sgn t| = 1 := by unfold sgn; split <;> norm_num
private theorem signed (t : ℝ) : sgn t*t = |t| := by
  unfold sgn
  split
  · next h => rw [one_mul,abs_of_nonneg h]
  · next h => rw [neg_one_mul,abs_of_neg (not_le.mp h)]

def fit (x y : Plane) := (sgn x.1*y.1+sgn x.2*y.2) / size x

theorem residual_fit (x y : Plane) (h : 0 < size x) : residual x y (fit x y) = dist x y := by
  have h1 : y.1-fit x y*x.1 = -sgn x.2*det x y/size x := by
    rw [fit,div_mul_eq_mul_div]
    field_simp
    rw [det,size,← signed,← signed]
    ring
  have h2 : y.2-fit x y*x.2 = sgn x.1*det x y/size x := by
    rw [fit,div_mul_eq_mul_div]
    field_simp
    rw [det,size,← signed,← signed]
    ring
  rw [residual,h1,h2,abs_div,abs_div,abs_mul,abs_mul,abs_neg,sgn_abs,sgn_abs,
    abs_of_pos h,one_mul,max_self]
  rfl

theorem distance (x y : Plane) (h : 0 < size x) :
    IsLeast (Set.range (residual x y)) (dist x y) := by
  refine ⟨⟨fit x y,residual_fit x y h⟩,?_⟩
  rintro t ⟨c,rfl⟩
  exact residual_lower x y h c

theorem radius_term (a : ℝ) (j : Fin 7) :
    let p := leading a j
    0 < dist (phase p) (drift p) ∧
    IsLeast (Set.range (residual (phase p) (drift p)))
      (normSq p / (|p.re|+|p.im|)) := by
  intro p
  have hp := leading_ne a j
  have hs := phase_nonzero p hp
  have hd := distance (phase p) (drift p) hs
  have ht : 0 < normSq p := normSq_pos.mpr hp
  refine ⟨div_pos (abs_pos.mpr (by rw [determinant]; exact ht.ne')) hs,?_⟩
  have hw : dist (phase p) (drift p) = normSq p / (|p.re|+|p.im|) := by
    rw [dist,determinant,abs_of_pos ht,size,phase_eq]
    simp [add_comm]
  rwa [hw] at hd

def reach (p : ℂ) := dist (phase p) (drift p)

theorem reach_eq (p : ℂ) : reach p = normSq p / (|p.re|+|p.im|) := by
  rw [reach,dist,determinant,abs_of_nonneg (normSq_nonneg p),size,phase_eq]
  simp [add_comm]

theorem reach_sq (p : ℂ) (hp : p ≠ 0) :
    (reach p)^2 ≤ normSq p ∧ normSq p ≤ 2 * (reach p)^2 := by
  have hw : 0 < |p.re|+|p.im| := by
    simpa [size,phase_eq,add_comm] using phase_nonzero p hp
  have h0 : normSq p = |p.re|^2+|p.im|^2 := by
    rw [sq_abs,sq_abs,normSq_apply]; ring
  have h1 : normSq p ≤ (|p.re|+|p.im|)^2 := by
    rw [h0]; nlinarith [mul_nonneg (abs_nonneg p.re) (abs_nonneg p.im)]
  have h2 : (|p.re|+|p.im|)^2 ≤ 2*normSq p := by
    rw [h0]; nlinarith [sq_nonneg (|p.re|-|p.im|)]
  rw [reach_eq,div_pow,div_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  constructor
  · rw [sq]
    exact mul_le_mul_of_nonneg_left h1 (normSq_nonneg _)
  · nlinarith [mul_le_mul_of_nonneg_left h2 (normSq_nonneg p)]

theorem reach_lt {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (h : 2*normSq p < normSq q) :
    reach p < reach q := by
  have h1 := (reach_sq p hp).1
  have h2 := (reach_sq q hq).2
  have hh : 0 ≤ reach q := by rw [reach_eq]; exact div_nonneg (normSq_nonneg _) (by positivity)
  nlinarith

def lengthSq (j : Fin 7) : ℤ := (centres j).1^2 + (centres j).2^2

theorem codes_sq :
    ∀ j : Fin 7, j ≠ 2 → j ≠ 5 → 2 * lengthSq 2 < lengthSq j := by decide +kernel

theorem norm_embed (j : Fin 7) : normSq (embed (centres j)) = (lengthSq j : ℝ) := by
  simp [embed,normSq_apply,lengthSq,pow_two]

theorem worst (a : ℝ) (j : Fin 7) :
    reach (leading a 2) ≤ reach (leading a j) ∧
    (reach (leading a 2) = reach (leading a j) ↔ j=2 ∨ j=5) := by
  by_cases h : j=2
  · simp [h]
  by_cases g : j=5
  · have he : leading a 5 = -leading a 2 := by
      rw [leading,leading,show centres 5 = (0,-1) by rfl,show centres 2 = (0,1) by rfl]
      simp [embed,neg_div]
    simp [g,he,reach_eq]
  have hx : 2*normSq (embed (centres 2)) < normSq (embed (centres j)) := by
    rw [norm_embed,norm_embed]
    exact_mod_cast codes_sq j h g
  have hm : 2*normSq (leading a 2) < normSq (leading a j) := by
    have hp := normSq_pos.mpr (Complex.exp_ne_zero ((a:ℂ)*(I-1)))
    have hs := normSq_pos.mpr (show (3:ℂ) ≠ 0 by norm_num)
    simp only [leading,map_mul,map_div₀]
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hx hs) hp
  have ht := reach_lt (leading_ne _ _) (leading_ne _ _) hm
  exact ⟨ht.le,iff_of_false ht.ne (by simp [h,g])⟩

end Reversals.ModFour
end
