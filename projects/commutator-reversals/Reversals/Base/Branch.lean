import Reversals.Base.Layers

/-! # Young branching, rectangular diagrams and the first differing cycle -/

set_option autoImplicit false

namespace Reversals.Young
open ShapesData.Shapes Finset
variable {n a r : ℕ} {l : Shape}

theorem hookCell_trans (h : Fits n a l) (i j : ℕ) :
    hookCell (trans l) j i = hookCell l i j := by
  have he : height (trans l) (i+1) = entry l i := by
    rw [← trans_entry (trans_fits h),trans_invol h]
  unfold hookCell
  rw [trans_entry h,he]
  by_cases hc : j < entry l i
  · have ht := (member_iff h i j).mp hc
    rw [if_pos ht,if_pos hc]; omega
  · rw [if_neg (mt (member_iff h i j).mpr hc),if_neg hc]

theorem hooks_trans (h : Fits n a l) : hooks (trans l) = hooks l := by
  rw [hooks_grid (trans_fits h) (show (trans l).length ≤ a by rw [trans_length]; exact cap h),
      hooks_grid h le_rfl,prod_comm]
  simp_rw [hookCell_trans h]

end Reversals.Young

namespace Reversals.Young
open ShapesData ShapesData.Shapes

@[simp] theorem pascal_eq (n k : ℕ) : pascal n k = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [pascal]
  | succ n ih =>
    cases k with
    | zero => simp [pascal]
    | succ k => simp only [pascal,Nat.choose,ih,Nat.cast_add]

theorem D_eq {n i : ℕ} (hi : 1 ≤ i) :
    D n i = (n.choose i : ℤ) - n.choose (i-1) := by
  simp [D,bin,show ((i:ℤ)-1).toNat=i-1 by omega]

theorem flat_shift (l : Shape) (a p t z m : ℕ) (h : a+1=p+t)
    (g : ∀ j, p ≤ j → j ≤ a → height l j = m) :
    (sweep l a p t z : ℤ)*fac m = z*fac (t+m) := by
  induction t generalizing p z with
  | zero => simp [sweep]
  | succ t ih =>
    rw [sweep_step,g p le_rfl (by omega),ih (p+1) _ (by omega)
      (fun j hj ha => g j (by omega) ha),show a+1-p+m=t+m+1 by omega,
      show t+1+m=t+m+1 by omega,fs]
    push_cast
    ring

end Reversals.Young

noncomputable section
namespace Reversals.Color
open Finset Virtual
variable {n : ℕ} {I : Type} [DecidableEq I] [Fintype I]

end Reversals.Color

namespace Reversals.Alt
open Finset Color
variable {d n : ℕ} {a : Vec d}

theorem facts_pos (p : Vec d) : 0 < facts p :=
  prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Finset Equiv Equiv.Perm
variable {d n : ℕ}

def decrement (p : Vec d) (i : Fin d) : Vec d := Function.update p i (p i-1)

theorem desc_lower (x k : ℕ) : (x:ℝ) * ((x-1).descFactorial k:ℝ) =
    ((x:ℝ)-k) * x.descFactorial k := by
  by_cases h : k ≤ x
  · rw [← Nat.cast_sub h,← Nat.cast_mul,← Nat.cast_mul,← Nat.descFactorial_succ]
    cases x with
    | zero => simp
    | succ x => rw [Nat.succ_sub_one,Nat.succ_descFactorial_succ]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show x-1 < k by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : x < k)]
    simp

theorem lower_prod (p : Vec d) (i : Fin d) (f : Fin d → ℕ → ℝ) (x y : ℝ)
    (hi : x * f i (p i-1) = y * f i (p i)) :
    x * ∏ j, f j (decrement p i j) = y * ∏ j, f j (p j) := by
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => f j (p j)) (mem_univ i),
    ← mul_assoc,← mul_assoc,decrement,Function.update_self,hi]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem lower_facts (p : Vec d) (i : Fin d) (hi : 0 < p i) :
    (p i:ℝ) * facts (decrement p i) = facts p := by
  have he := lower_prod p i (fun _ j => (j.factorial:ℝ)) (p i) 1 (by
    rw [one_mul,← Nat.cast_mul]
    have h := Nat.factorial_succ (p i-1)
    rw [Nat.sub_add_cancel hi] at h
    rw [← h])
  exact he.trans (one_mul _)

theorem lower_term (a : Vec d) (σ : G d) (i : Fin d) :
    (base a i:ℝ) * deltaTerm (decrement (base a) i) σ =
    ((base a i:ℝ) - (σ i).rev.val) * deltaTerm (base a) σ :=
  lower_prod (base a) i (fun j x => (x.descFactorial (σ j).rev.val:ℝ)) _ _ (desc_lower _ _)

theorem lower_sum (a : Vec d) (σ : G d) (hn : ∑ i, a i = n) :
    ∑ i, ((base a i:ℝ) - (σ i).rev.val) = n := by
  simp only [base,Nat.cast_add,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum,hn]
  rw [Equiv.sum_comp σ (fun i : Fin d => i.rev.val),add_sub_cancel_right]

theorem lower_vand (a : Vec d) (hn : ∑ i, a i = n) :
    ∑ i, (base a i:ℝ) * vand (decrement (base a) i) = (n:ℝ) * vand (base a) := by
  simp_rw [← det_vand,determinant_expansion,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← lower_sum a σ hn,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,lower_term,mul_left_comm]

theorem lower_zero (p : Vec d) (i j : Fin d) (hij : i < j)
    (he : p i = p j+1) : vand (decrement p i) = 0 := by
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  rw [if_pos hij,decrement,Function.update_self,Function.update_of_ne hij.ne',he,
    Nat.add_sub_cancel,sub_self]

end Reversals.Alt
end

namespace Reversals.Young
open ShapesData ShapesData.Shapes
variable {l : Shape} {n a i d : ℕ}

theorem degree_pos (h : Fits n a l) : 0 < degree l := by
  rw [degree_eq h]
  exact Nat.cast_pos.mpr ((Alt.natural n).dim_pos _)

theorem degree_trans (h : Fits n a l) : degree (trans l) = degree l := by
  rw [degree,degree,total_rows (trans_fits h),total_rows h,hooks_trans h]

def corner (l : Shape) (i : ℕ) : Prop := entry l (i+1) < entry l i

instance cornerDec (l : Shape) (i : ℕ) : Decidable (corner l i) :=
  inferInstanceAs (Decidable (_ < (entry l i)))

def remove : Shape → ℕ → Shape
  | [], _ => []
  | r::l, 0 => if r = 1 then l else (r-1)::l
  | r::l, j+1 => r::remove l j

theorem corner_lt (hi : corner l i) : i < l.length := by
  by_contra! h
  rw [corner,entry_out h] at hi
  omega

theorem remove_length (l : Shape) (i : ℕ) : (remove l i).length ≤ l.length := by
  induction l generalizing i with
  | nil => simp [remove]
  | cons r l ih =>
    cases i with
    | zero => simp only [remove];split <;> simp
    | succ i => simpa only [remove,List.length_cons,Nat.succ_le_succ_iff] using ih i

theorem corner_zero {r : ℕ} : corner (r::l) 0 ↔ l.headD 0 < r := by
  simp [corner]

theorem corner_succ {r : ℕ} : corner (r::l) (i+1) ↔ corner l i := by
  simp [corner]

theorem remove_fits (h : Fits n a l) (hi : corner l i) :
    ∃ k, n = k+1 ∧ Fits k a (remove l i) := by
  induction h generalizing i with
  | nil => simp at *; have := corner_lt hi; simp at this
  | @cons r b cap l hr hc ht ih =>
    cases i with
    | zero =>
      have he := corner_zero.mp hi
      rw [remove]
      split
      next heq => exact ⟨b,by omega,recapped ht (by omega)⟩
      next heq => exact ⟨r-1+b,by omega,Fits.cons (by omega) (by omega) (recapped ht (by omega))⟩
    | succ i =>
      obtain ⟨k,rfl,hk⟩ := ih (corner_succ.mp hi)
      exact ⟨r+k,rfl,Fits.cons hr hc hk⟩

theorem remove_entry (h : Fits n a l) (hi : corner l i) (j : ℕ) :
    entry (remove l i) j = if j = i then entry l j - 1 else entry l j := by
  induction h generalizing i j with
  | nil => have := corner_lt hi; simp at this
  | @cons r b cap l hr hc ht ih =>
    cases i with
    | zero =>
      have he := corner_zero.mp hi
      by_cases heq : r = 1
      · have hl : l = [] := by
          cases ht with
          | nil => rfl
          | cons => simp only [List.headD_cons] at he;omega
        subst l
        cases j <;> simp [remove,heq,entry]
      cases j <;> simp [remove,heq]
    | succ i =>
      cases j with
      | zero => simp [remove]
      | succ j => simpa only [remove,entry_succ,Nat.succ.injEq] using ih (corner_succ.mp hi) j

theorem remove_base (h : Fits n a l) {q : Fin d} (hi : corner l q.val) :
    Alt.base (Alt.padded (remove l q.val) d) =
    Alt.decrement (Alt.base (Alt.padded l d)) q := by
  funext j
  rw [Alt.decrement,Alt.base,Alt.padded,remove_entry h hi]
  by_cases he : j = q
  · subst j
    rw [Function.update_self,Alt.base,Alt.padded,if_pos rfl]
    unfold corner at hi
    omega
  rw [Function.update_of_ne he,if_neg (fun h => he (Fin.ext h))]
  rfl

end Reversals.Young

namespace Reversals.Young
open ShapesData.Shapes Alt Finset
variable {l : Shape} {n a d : ℕ}

theorem degree_vand (h : Fits n a l) (hl : l.length ≤ d) :
    (degree l:ℝ) * facts (base (padded l d)) = (n.factorial:ℝ)*vand (base (padded l d)) := by
  have he := degree_mul h
  rw [fac_eq] at he
  rw [← hooks_vand h hl,← mul_assoc]
  congr 1
  exact_mod_cast he

theorem illegal_zero (h : Fits n a l) (hl : l.length ≤ d) (q : Fin d) (hi : ¬corner l q.val) :
    (base (padded l d) q:ℝ) * vand (decrement (base (padded l d)) q) = 0 := by
  have he : entry l (q.val+1) = entry l q.val := le_antisymm
    (entry_anti h (Nat.le_succ _)) (le_of_not_gt hi)
  by_cases hk : q.val+1 < d
  · let j : Fin d := ⟨q.val+1,hk⟩
    rw [lower_zero _ q j (show q.val < q.val+1 from q.val.lt_succ_self) (by
      simp only [base,padded,Fin.val_rev,j,he]; omega),mul_zero]
  rw [entry_out (by omega)] at he
  have hb : base (padded l d) q = 0 := by
    simp only [base,padded,Fin.val_rev,← he]
    omega
  rw [hb,Nat.cast_zero,zero_mul]

theorem branch_term (h : Fits (n+1) a l) (hl : l.length ≤ d) (q : Fin d) :
    ((if corner l q.val then (degree (remove l q.val):ℝ) else 0) * facts (base (padded l d))) =
      (n.factorial:ℝ) * ((base (padded l d) q:ℝ) *
        vand (decrement (base (padded l d)) q)) := by
  by_cases hi : corner l q.val
  · obtain ⟨k,hk,hf⟩ := remove_fits h hi
    obtain rfl : n = k := by omega
    have he := degree_vand hf ((remove_length _ _).trans hl)
    rw [remove_base h hi] at he
    have hp : 0 < base (padded l d) q := by
      unfold corner at hi
      simp only [base,padded];omega
    rw [if_pos hi,← lower_facts _ q hp,mul_left_comm,he,mul_left_comm]
  rw [if_neg hi,zero_mul,illegal_zero h hl q hi,mul_zero]

theorem branching (h : Fits (n+1) a l) :
    degree l = ∑ i ∈ range l.length, if corner l i then degree (remove l i) else 0 := by
  have ht : ∑ j, padded l l.length j = n+1 :=
    (Fin.sum_univ_eq_sum_range _ _).trans ((entry_sum _ le_rfl).trans (total_rows h))
  have he := degree_vand h (d:=l.length) le_rfl
  have hf := lower_vand _ ht
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  apply mul_right_cancel₀ (facts_pos (base (padded l l.length))).ne'
  rw [he,Int.cast_sum,← Fin.sum_univ_eq_sum_range,sum_mul,Nat.factorial_succ,Nat.cast_mul,
    mul_comm ((n+1:ℕ):ℝ),mul_assoc,← hf,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [Int.cast_ite,Int.cast_zero]
  exact (branch_term h le_rfl q).symm

end Reversals.Young

namespace Reversals.Young
open ShapesData.Shapes Finset
variable {l : Shape} {n a i j r k : ℕ}

theorem cut (h : Fits (n+1) a l) (hi : corner l i) : Fits n a (remove l i) := by
  obtain ⟨k,hk,g⟩ := remove_fits h hi
  exact Nat.succ.inj hk ▸ g

theorem corner_nonneg (h : Fits (n+1) a l) (i : ℕ) :
    0 ≤ if corner l i then degree (remove l i) else 0 := by
  split
  next hi => exact (degree_pos (cut h hi)).le
  next => exact le_rfl

theorem one_cut (h : Fits (n+1) a l) (hi : corner l i) : degree (remove l i) ≤ degree l := by
  rw [branching h]
  have e := single_le_sum (s:=range l.length) (fun j _ => corner_nonneg h j)
    (mem_range.mpr (corner_lt hi))
  rwa [if_pos hi] at e

theorem two_cuts (h : Fits (n+1) a l) (hi : corner l i) (hj : corner l j) (hij : i < j) :
    degree (remove l i) + degree (remove l j) ≤ degree l := by
  rw [branching h]
  have e := sum_le_sum_of_subset_of_nonneg
    (show ({i,j} : Finset ℕ) ⊆ range l.length by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact mem_range.mpr (corner_lt hi)
      exact mem_range.mpr (corner_lt hj)) (fun k _ _ => corner_nonneg h k)
  simpa [hi,hj,hij.ne] using e

theorem last_corner (hr : 0 < r) (k : ℕ) : corner (List.replicate (k+1) r) k := by
  induction k with
  | zero => simpa [List.replicate,corner_zero] using hr
  | succ k ih => rw [List.replicate_succ,corner_succ]; exact ih

theorem split_corners (h : Fits n a l) :
    l = List.replicate l.length (l.headD 0) ∨ ∃ i j, i < j ∧ corner l i ∧ corner l j := by
  induction h with
  | nil => exact Or.inl rfl
  | @cons r b cap l hr hc ht ih =>
    rcases ih with he|⟨i,j,hij,hi,hj⟩
    · cases ht with
      | nil => exact Or.inl rfl
      | @cons s c _ t hs hw _ =>
        simp only [List.length_cons,List.headD_cons] at he
        by_cases heq : s = r
        · subst s; left
          rw [List.length_cons,List.headD_cons,List.replicate_succ]
          exact congrArg _ he
        right
        refine ⟨0,t.length+1,by omega,corner_zero.mpr ?_,corner_succ.mpr ?_⟩
        · simp only [List.headD_cons];omega
        rw [he]
        exact last_corner hs _
    exact Or.inr ⟨i+1,j+1,by omega,corner_succ.mpr hi,corner_succ.mpr hj⟩

theorem rect_cut (hr : 2 ≤ r) (k : ℕ) :
    remove (List.replicate (k+1) r) k = List.replicate k r ++ [r-1] := by
  induction k with
  | zero => simp [List.replicate,remove,show r ≠ 1 by omega]
  | succ k ih =>
    rw [List.replicate_succ,remove,ih,List.replicate_succ,List.cons_append]

theorem rect_two (hr : 2 ≤ r) (k : ℕ) :
    corner (remove (List.replicate (k+2) r) (k+1)) k ∧
    corner (remove (List.replicate (k+2) r) (k+1)) (k+1) := by
  rw [rect_cut hr]
  induction k with
  | zero =>
    simp [List.replicate,corner_zero,corner_succ]
    omega
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,corner_succ,corner_succ (i:=k+1)]
    exact ih

theorem rect_dims (h : Fits n a l) (he : l = List.replicate l.length (l.headD 0)) :
    n = l.length * l.headD 0 := by
  have hs := congrArg List.sum he
  rw [total_rows h,List.sum_replicate,smul_eq_mul] at hs
  exact hs

end Reversals.Young

namespace Reversals.Young
open ShapesData ShapesData.Shapes
variable {l : Shape} {n a b i : ℕ}

theorem dim_D_pos (hi : 1 ≤ i) (hw : 2*i ≤ n) : 0 < D n i := by
  rw [← dim_D hi hw]; exact degree_pos (first_valid hi hw)

theorem dim_row (h : Fits b a l) (ha : 1 ≤ a) (u : ℕ) :
    (((u:ℤ)+1)*(a+1)-b) * degree l * fac (a+b) * fac u ≤
      degree (a::l) * fac b * fac (a+u+1) := by
  have hf := Fits.cons ha le_rfl h
  have ht := mul_le_mul_of_nonneg_left (row_bound h u)
    (mul_pos (degree_pos hf) (degree_pos h)).le
  rw [← degree_mul hf,← degree_mul h]
  linarith only [ht]

end Reversals.Young

namespace Reversals.Young
open ShapesData.Shapes
variable {l : Shape} {n a i k r : ℕ}

theorem remove_cap (h : Fits n a l) (hi : corner l i) :
    (remove l i).headD 0 ≤ l.headD 0 := by
  rw [← entry_zero,remove_entry h hi,entry_zero]
  split <;> omega

end Reversals.Young

namespace Reversals.Young
open ShapesData ShapesData.Shapes
variable {k r : ℕ}

theorem rect_fit (k : ℕ) (hr : 1 ≤ r) : Fits (k*r) r (List.replicate k r) := by
  induction k with
  | zero => rw [zero_mul];exact Fits.nil
  | succ k ih =>
    rw [List.replicate_succ,add_mul,one_mul,add_comm]
    exact Fits.cons hr le_rfl ih

theorem rect_height (k : ℕ) {j : ℕ} (hj : j ≤ r) : height (List.replicate k r) j = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp [height,hj] at ih ⊢

theorem rect_trans (hk : 1 ≤ k) (hr : 1 ≤ r) :
    trans (List.replicate k r) = List.replicate r k := by
  have he : (List.replicate k r).headD 0 = r := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [List.replicate_succ];rfl
  apply ext (by rw [trans_length,he,List.length_replicate])
  intro i
  by_cases hi : i < r
  · rw [trans_entry (rect_fit k hr),rect_height _ hi]
    simp [entry,List.getElem?_eq_getElem (show i < (List.replicate r k).length by simpa)]
  rw [entry_out (by rw [trans_length,he];omega),
      entry_out (by rw [List.length_replicate];omega)]

theorem rect_symm (hk : 1 ≤ k) (hr : 1 ≤ r) :
    degree (List.replicate k r) = degree (List.replicate r k) := by
  rw [← rect_trans hk hr,degree_trans (rect_fit k hr)]

theorem rect_hooks (k r : ℕ) :
    (hooks (List.replicate (k+1) r):ℤ) * fac k =
    (hooks (List.replicate k r):ℤ) * fac (r+k) := by
  rw [List.replicate_succ]
  exact flat_shift _ _ _ _ _ _ (by omega) (fun _ _ hj => rect_height _ hj)

theorem rect_formula (k : ℕ) (hr : 1 ≤ r) :
    degree (List.replicate (k+1) r) * fac (r+k) * fac (k*r) =
      degree (List.replicate k r) * fac k * fac ((k+1)*r) := by
  rw [← degree_mul (rect_fit k hr),← degree_mul (rect_fit (k+1) hr)]
  have h := congrArg (fun z => z * degree (List.replicate k r) *
    degree (List.replicate (k+1) r)) (rect_hooks k r)
  dsimp only at h
  linarith only [h]

theorem rect_fac (hk : 3 ≤ k) (hr : 3 ≤ r) (j : ℕ) (hj : j ≤ r) :
    2^j * fac (j+k) * fac (k*r) ≤ fac k * fac (j+k*r) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := ih (by omega)
    have he : 2*((j:ℤ)+k+1) ≤ j+↑(k*r:ℕ)+1 := by
      push_cast
      have hk' : 3 ≤ (k:ℤ) := by omega
      have hr' : 3 ≤ (r:ℤ) := by omega
      have hj' : (j:ℤ)+1 ≤ r := by omega
      nlinarith
    have hp := mul_le_mul ht he (by omega) (mul_pos (fac_pos _) (fac_pos _)).le
    rw [Nat.succ_add,Nat.succ_add,fs (j+k),fs (j+k*r),pow_succ]
    push_cast at hp ⊢
    linarith only [hp]

theorem rect_grow (hk : 3 ≤ k) (hr : 3 ≤ r) :
    2^r * degree (List.replicate k r) ≤ degree (List.replicate (k+1) r) := by
  have ht := rect_fac hk hr r le_rfl
  have hv := mul_le_mul_of_nonneg_left ht (degree_pos (rect_fit k (by omega : 1 ≤ r))).le
  have hx := rect_formula k (by omega : 1 ≤ r)
  rw [add_mul,one_mul,add_comm (k*r) r] at hx
  apply le_of_mul_le_mul_right _ (fac_pos (k*r))
  apply le_of_mul_le_mul_right _ (fac_pos (r+k))
  linarith only [hv,hx]

end Reversals.Young

noncomputable section
namespace Reversals.Cycles
open Finset Equiv Detect Alt Young Color
variable {n d i : ℕ} {g : G n} {a : Vec (d+1)} {σ : G (d+1)}

theorem strict_light {u : Paint g d} (hu : target a σ (weights g u)) (ha : n < a 0 + i) :
    light i u := by
  intro c hc
  have he := budget hu (i:=i-1) (by omega)
  have hl := length_bound hc
  have := len_pos g c
  omega

end Reversals.Cycles
end

noncomputable section
namespace Reversals.Cycles
open Color Finset Alt Detect Equiv Equiv.Perm
variable {n d i : ℕ} {g h : G n} {a : Vec (d+1)} {σ : G (d+1)}

theorem heavy_zero (ha : n < a 0 + i) (σ : G (d+1)) :
    heavyCount g i (target a σ) = 0 := by
  apply sum_eq_zero
  intro u _
  split
  next he => exact (he.2 (strict_light he.1 ha)).elim
  next => rfl

theorem wide (hi : First (shape g) (shape h) i) (ha : n < a 0 + i) :
    chi n a g = chi n a h := by
  rw [chi_apply,chi_apply]
  apply sum_congr rfl
  intro σ _
  rw [split_count g i,split_count h i,light_eq hi,heavy_zero ha,heavy_zero ha]

end Reversals.Cycles
end
