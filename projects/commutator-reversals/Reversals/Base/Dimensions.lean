import Reversals.Base.Twist
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Hook lengths and two-row dimensions -/

set_option autoImplicit false

noncomputable section
namespace Reversals.Alt
open Young ShapesData.Shapes Finset
variable {r d b : ℕ} {l : Shape}

def horizontal (l : Shape) (j : Fin r) := r - j.val + height l (j.val+1)
def vertical (l : Shape) (r : ℕ) (i : Fin d) := r + i.val + 1 - entry l i.val

theorem horizontal_lt (l : Shape) : StrictAnti (horizontal (r:=r) l) := by
  intro i j hi
  have hh := height_anti l (show i.val+1 ≤ j.val+1 by omega)
  unfold horizontal
  omega

theorem vertical_lt (h : Fits b r l) : StrictMono (vertical (d:=d) l r) := by
  intro i j hi
  have hh := entry_anti h (show i.val ≤ j.val by omega)
  have hm := entry_bound h i.val
  unfold vertical
  omega

theorem cross_ne (h : Fits b r l) (i : Fin d) (j : Fin r) :
    horizontal l j ≠ vertical l r i := by
  have he := member_iff h i.val j.val
  have hb := entry_bound h i.val
  unfold horizontal vertical
  omega

def combined (l : Shape) (r d : ℕ) : Fin r ⊕ Fin d → ℕ :=
  Sum.elim (horizontal l) (vertical l r)

theorem combined_injective (h : Fits b r l) : Function.Injective (combined l r d) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl ((horizontal_lt _).injective e)
  · exact (cross_ne h j i e).elim
  · exact (cross_ne h i j e.symm).elim
  · exact congrArg Sum.inr ((vertical_lt h).injective e)

theorem combined_bounds (h : Fits b r l) (hl : l.length ≤ d) (z : Fin r ⊕ Fin d) :
    1 ≤ combined l r d z ∧ combined l r d z ≤ r+d := by
  cases z with
  | inl j =>
    change 1 ≤ horizontal l j ∧ horizontal l j ≤ _
    have hh : height l (j.val+1) ≤ d := (List.length_filter_le _ _).trans hl
    unfold horizontal
    omega
  | inr i =>
    change 1 ≤ vertical l r i ∧ vertical l r i ≤ _
    have hh := entry_bound h i.val
    unfold vertical
    omega

theorem prod_succ (c : ℕ) : ∏ i : Fin c, (i.val+1) = c.factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Fin.prod_univ_castSucc,Nat.factorial_succ,mul_comm]
    exact congrArg ((c+1)*·) ih

theorem combined_prod (h : Fits b r l) (hl : l.length ≤ d) :
    (∏ j : Fin r, horizontal l j) * (∏ i : Fin d, vertical l r i) = (r+d).factorial := by
  let f : Fin r ⊕ Fin d → Fin (r+d) := fun z =>
    ⟨combined l r d z - 1,by have := combined_bounds h hl z; omega⟩
  have hf : Function.Injective f := by
    intro x y he
    have hu := combined_bounds h hl x
    have hv := combined_bounds h hl y
    have hw : combined l r d x - 1 = combined l r d y - 1 := congrArg Fin.val he
    apply combined_injective h
    omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,by simp⟩)
  have he : (∏ z, combined l r d z) = (r+d).factorial := by
    rw [← prod_succ]
    apply Fintype.prod_equiv e
    intro z
    exact (Nat.sub_add_cancel (combined_bounds h hl z).1).symm
  rw [Fintype.prod_sum_type] at he
  exact he

theorem row_combined (h : Fits b r l) (hl : l.length ≤ d) :
    hooks (r::l) * (∏ i : Fin d, vertical l r i) = hooks l * (r+d).factorial := by
  rw [hooks_step l (le_refl r),← Fin.prod_univ_eq_prod_range,mul_assoc,← combined_prod h hl]
  have he (j : Fin r) : hookCell (r::l) 0 j.val = horizontal l j := by
    rw [hookCell_head _ j.isLt,horizontal,Nat.add_comm 1 j.val,
      show r+1-(j.val+1)=r-j.val by omega]
  simp_rw [he]

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Finset Equiv Equiv.Perm Matrix
variable {d n : ℕ} {a : Vec d}

def detMatrix (p : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ((p i).descFactorial j.rev.val:ℝ)

def vand (p : Vec d) := ∏ i : Fin d, ∏ j : Fin d, if i < j then (p i:ℝ) - p j else 1

theorem determinant_expansion (p : Vec d) :
    (detMatrix p).det = ∑ σ : G d, eps σ * deltaTerm p σ := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  rfl

theorem determinant_rev (p : Vec d) :
    (detMatrix p).det = (vandermonde (fun i : Fin d => (p i.rev:ℝ))).det := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm (detMatrix p),
    det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun i => descPochhammer ℝ i.val)
      (fun _ => descPochhammer_natDegree _ _) (fun _ => monic_descPochhammer _ _)]
  congr 1
  ext i j
  change ((p i.rev).descFactorial j.rev.rev.val:ℝ) = _
  rw [Fin.rev_rev,Matrix.of_apply,descPochhammer_eval_eq_descFactorial]

theorem det_vand (p : Vec d) : (detMatrix p).det = vand p := by
  rw [determinant_rev,det_vandermonde,vand]
  have e (i : Fin d) : ∏ j ∈ Ioi i, ((p j.rev:ℝ) - p i.rev) =
      ∏ j : Fin d, if i < j then (p j.rev:ℝ) - p i.rev else 1 := by
    rw [← prod_filter]
    have h : univ.filter (fun j : Fin d => i < j) = Ioi i := by ext; simp
    rw [h]
  simp_rw [e]
  rw [prod_comm]
  apply Fintype.prod_equiv Fin.revPerm
  intro j
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  change _ = if j.rev < i.rev then _ else _
  simp only [Fin.rev_lt_rev]
  rfl

theorem vand_pos {p : Vec d} (hp : StrictAnti p) : 0 < vand p := by
  apply prod_pos
  intro i _
  apply prod_pos
  intro j _
  split
  next h => exact sub_pos.mpr (Nat.cast_lt.mpr (hp h))
  next => exact one_pos

theorem chi_vand (hn : ∑ i, a i = n) :
    chi n a 1 * facts (base a) = (n.factorial:ℝ) * vand (base a) := by
  rw [chi_apply,← det_vand,determinant_expansion,sum_mul,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [mul_assoc,target_count σ hn]
  ring

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Young ShapesData.Shapes Finset
variable {r d b n c : ℕ} {l : Shape}

def padded (l : Shape) (d : ℕ) : Vec d := fun i => entry l i.val

@[simp] theorem base_zero (l : Shape) (r d : ℕ) :
    base (padded (r::l) (d+1)) 0 = r+d := by
  simp [base,padded,Fin.val_rev]

@[simp] theorem base_succ (l : Shape) (r : ℕ) (i : Fin d) :
    base (padded (r::l) (d+1)) i.succ = base (padded l d) i := by
  simp only [base,padded,Fin.val_rev,Fin.val_succ,entry_succ]
  omega

theorem facts_cons (l : Shape) (r d : ℕ) :
    facts (base (padded (r::l) (d+1))) =
      ((r+d).factorial:ℝ)*facts (base (padded l d)) := by
  unfold facts
  rw [Fin.prod_univ_succ]
  simp only [base_zero,base_succ]

theorem diff_head (h : Fits b r l) (j : Fin d) :
    (↑(r+d):ℝ) - base (padded l d) j = (vertical l r j:ℝ) := by
  have hb := entry_bound h j.val
  have he : r+d = vertical l r j + base (padded l d) j := by
    rw [base,padded,vertical,Fin.val_rev]
    omega
  rw [he,Nat.cast_add,add_sub_cancel_right]

theorem vand_cons (h : Fits b r l) (d : ℕ) :
    vand (base (padded (r::l) (d+1))) =
      (↑(∏ j : Fin d, vertical l r j):ℝ) * vand (base (padded l d)) := by
  unfold vand
  rw [Fin.prod_univ_succ,Nat.cast_prod]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp only [lt_self_iff_false,if_false,one_mul,base_zero,base_succ]
    apply prod_congr rfl
    intro j _
    rw [if_pos (Fin.succ_pos j),diff_head h]
  · apply prod_congr rfl
    intro i _
    rw [Fin.prod_univ_succ,if_neg (not_lt_of_ge (Fin.succ_pos i).le),one_mul]
    simp only [Fin.succ_lt_succ_iff,base_succ]

theorem hooks_cons (h : Fits b r l) (hl : l.length ≤ d)
    (ih : (hooks l:ℝ) * vand (base (padded l d)) = facts (base (padded l d))) :
    (hooks (r::l):ℝ) * vand (base (padded (r::l) (d+1))) =
      facts (base (padded (r::l) (d+1))) := by
  rw [vand_cons h,facts_cons,← mul_assoc,← Nat.cast_mul,row_combined h hl,Nat.cast_mul,← ih]
  ring

theorem hooks_vand (h : Fits b c l) (hl : l.length ≤ d) :
    (hooks l:ℝ) * vand (base (padded l d)) = facts (base (padded l d)) := by
  induction d generalizing b c l with
  | zero =>
    have h0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [hooks,vand,facts]
  | succ d ih =>
    cases h with
    | nil =>
      have he := hooks_cons (Fits.nil (cap:=0)) (d:=d) (by simp) (ih Fits.nil (c:=0) (by simp))
      have hp : padded [0] (d+1) = padded [] (d+1) := by
        funext i
        cases i using Fin.cases <;> simp [padded,entry]
      rw [hp,show hooks [0] = hooks [] by rfl] at he
      exact he
    | cons _ _ ht =>
      exact hooks_cons ht (by simpa using hl) (ih ht (by simpa using hl))

theorem degree_hooks (x : CycleType n) :
    irrep x 1 * (hookProduct x : ℝ) = (n.factorial:ℝ) := by
  have ht : (hookProduct x:ℝ) * vand (base (vector x)) = facts (base (vector x)) :=
    hooks_vand (valid x) (le_trans (shape_height (valid x)).2 (Nat.le_succ _))
  apply mul_right_cancel₀ (vand_pos (base_strict (vector_anti x))).ne'
  rw [mul_assoc,ht]
  exact chi_vand (vector_sum x)

theorem dim_hook (x : CycleType n) :
    (natural n).dim x * hookProduct x = n.factorial := by
  have hd : irrep x 1 = ((natural n).dim x:ℝ) := (natural n).deg x
  have ht := degree_hooks x
  rw [hd] at ht
  exact_mod_cast ht

end Reversals.Alt
end

namespace Reversals.Young
open ShapesData ShapesData.Shapes
variable {l : Shape} {n a i d : ℕ}

def degree (l : Shape) : ℤ := (l.sum.factorial / hooks l : ℕ)

theorem dim_list (h : Fits n a l) :
    (Alt.natural n).dim (partition h) * hooks l = n.factorial := by
  simpa only [hookProduct,rows_partition] using Alt.dim_hook (partition h)

theorem degree_eq (h : Fits n a l) :
    degree l = ((Alt.natural n).dim (partition h) : ℤ) := by
  have hp : 0 < hooks l := by simpa [hookProduct] using hookProduct_pos (partition h)
  rw [degree,total_rows h,← dim_list h,Nat.mul_div_cancel _ hp]

theorem degree_mul (h : Fits n a l) : degree l * (hooks l:ℤ) = fac n := by
  rw [degree_eq h,← Nat.cast_mul,dim_list h,fac_eq]

end Reversals.Young

namespace Reversals.Young
open ShapesData ShapesData.Shapes
variable {l : Shape} {n a b i : ℕ}

theorem dim_D (hi : 1 ≤ i) (hw : 2*i ≤ n) :
    degree (first n i) = D n i :=
  (same (degree_mul (first_valid hi hw)) (eval_D hi hw)).mp rfl

end Reversals.Young
