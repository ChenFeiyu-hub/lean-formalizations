import Reversals.Base.Fourier
import Reversals.Base.Diagrams

/-! # Colourings, alternants and the concrete character table -/

set_option autoImplicit false

noncomputable section
namespace Reversals.Color
open Equiv Equiv.Perm Finset Virtual
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def hist (w : Fin n → I) (i : I) := ∑ j, if w j = i then 1 else 0

omit [Fintype I] in
theorem hist_card (w : Fin n → I) (i : I) :
    hist w i = Fintype.card {j // w j = i} := by
  simp [hist,Fintype.card_subtype]

theorem hist_sum (w : Fin n → I) : ∑ i, hist w i = n := by
  unfold hist
  rw [sum_comm]
  simp

omit [Fintype I] in
theorem hist_comp (w : Fin n → I) (g : G n) : hist (w ∘ g) = hist w := by
  funext i
  exact Equiv.sum_comp g (fun j => if w j = i then (1:ℕ) else 0)

def eta (n : ℕ) (v : I → ℕ) : ClassFun ℝ n := fun g =>
  ∑ w : Fin n → I, if hist w = v ∧ w ∘ g = w then 1 else 0

def words (n : ℕ) (v : I → ℕ) := {w : Fin n → I // hist w = v}

instance (v : I → ℕ) : Fintype (words n v) := by unfold words; infer_instance
instance (v : I → ℕ) : DecidableEq (words n v) := by unfold words; infer_instance

instance (v : I → ℕ) : MulAction (G n) (words n v) where
  smul g w := ⟨w.val ∘ (g⁻¹ : G n), (hist_comp _ _).trans w.property⟩
  one_smul w := by apply Subtype.ext; funext; rfl
  mul_smul g h w := by apply Subtype.ext; funext; rfl

omit [Fintype I] in
theorem fixed_iff {v : I → ℕ} (w : words n v) (g : G n) :
    g • w = w ↔ w.val ∘ g = w.val := by
  rw [smul_eq_iff_eq_inv_smul g,eq_comm,Subtype.ext_iff]
  change w.val ∘ ((g⁻¹)⁻¹ : G n) = w.val ↔ _
  rw [inv_inv]

theorem perm_trace {X : Type} [Fintype X] [DecidableEq X] [MulAction (G n) X] (g : G n) :
    (FDRep.of (Representation.ofMulAction ℝ (G n) X)).character g =
    ∑ x : X, if g • x = x then 1 else 0 := by
  change LinearMap.trace ℝ (X →₀ ℝ) (Representation.ofMulAction ℝ (G n) X g) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ Finsupp.basisSingleOne,Matrix.trace]
  apply sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change Representation.ofMulAction ℝ (G n) X g (Finsupp.single x 1) x = _
  rw [Representation.ofMulAction_single,Finsupp.single_apply]

theorem eta_char (n : ℕ) (v : I → ℕ) :
    eta n v = (FDRep.of (Representation.ofMulAction ℝ (G n) (words n v))).character := by
  funext g
  rw [perm_trace,eta]
  simp_rw [fixed_iff]
  symm
  change (∑ w : {w : Fin n → I // hist w = v}, if w.val ∘ g = w.val then (1:ℝ) else 0) = _
  rw [← Finset.sum_subtype (univ.filter (fun w => hist w = v)) (p:=fun w => hist w = v)
    (fun _ => by simp) (fun w => if w ∘ g = w then (1:ℝ) else 0)]
  simp only [sum_filter,ite_and]

theorem eta_virtual (n : ℕ) (v : I → ℕ) : IsVirtual (eta n v) := by
  rw [eta_char]
  exact Virtual.character _

end Reversals.Color
end

noncomputable section
namespace Reversals.Color
open Equiv Finset Virtual
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem realize (v : I → ℕ) (h : ∑ i, v i = n) :
    ∃ w : Fin n → I, hist w = v := by
  let E := Fintype.equivOfCardEq (α:=Fin n) (β:=Σ i, Fin (v i)) (by
    simp [Fintype.card_sigma,h])
  refine ⟨fun j => (E j).1,?_⟩
  funext i
  unfold hist
  rw [Equiv.sum_comp E (fun x => if x.1=i then (1:ℕ) else 0)]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype I] in
theorem transitive (x y : Fin n → I) (h : hist x = hist y) :
    ∃ g : G n, y ∘ g = x := by
  let e (i : I) := Fintype.equivOfCardEq (α:={j // x j = i}) (β:={j // y j = i})
    (by rw [← hist_card,← hist_card,h])
  exact ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩

theorem avg (v : I → ℕ) (h : ∑ i, v i = n) :
    ∑ g : G n, eta n v g = groupOrder ℝ n := by
  obtain ⟨x,hx⟩ := realize v h
  have he (y : Fin n → I) :
      (∑ g : G n, if hist y = v ∧ y ∘ g = y then (1:ℝ) else 0) =
      ∑ g : G n, if x ∘ g = y then (1:ℝ) else 0 := by
    by_cases hy : hist y = v
    · obtain ⟨k,hk⟩ := transitive x y (hx.trans hy.symm)
      symm
      apply Fintype.sum_equiv (Equiv.mulLeft k)
      intro g
      simp only [hy,true_and,← hk]
      rfl
    · have hn (g : G n) : x ∘ g ≠ y := by
        rintro rfl
        exact hy ((hist_comp x _).trans hx)
      simp [hy,hn]
  unfold eta
  rw [sum_comm]
  simp_rw [he]
  rw [sum_comm]
  simp [groupOrder]

def masses (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] : Finset (I → ℕ) :=
  univ.image (hist (n:=n))

@[simp] theorem mem_masses {v : I → ℕ} : v ∈ masses n I ↔ ∑ i, v i = n := by
  constructor
  · intro hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact hist_sum w
  · intro hv
    obtain ⟨w,hw⟩ := realize v hv
    exact mem_image.mpr ⟨w,mem_univ _,hw⟩

def etaWhere (n : ℕ) (P : (I → ℕ) → Prop) [DecidablePred P] : ClassFun ℝ n :=
  fun g => ∑ w : Fin n → I, if P (hist w) ∧ w ∘ g = w then 1 else 0

theorem etaWhere_eq (n : ℕ) (P : (I → ℕ) → Prop) [DecidablePred P] :
    etaWhere n P = ∑ v ∈ masses n I with P v, eta n v := by
  funext g
  rw [sum_apply]
  simp only [etaWhere,eta]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hp : P (hist w)
  · rw [sum_eq_single_of_mem (hist w) (mem_filter.mpr ⟨mem_masses.mpr (hist_sum w),hp⟩)]
    · simp [hp]
    · intro u _ he
      exact if_neg fun h => he h.1.symm
  · rw [if_neg (fun h => hp h.1)]
    symm
    apply sum_eq_zero
    intro u hu
    have hu' := (mem_filter.mp hu).2
    have hn : hist w ≠ u := by rintro rfl; contradiction
    simp [hn]

theorem avg_where (n : ℕ) (P : (I → ℕ) → Prop) [DecidablePred P] :
    (∑ g : G n, etaWhere n P g) =
    groupOrder ℝ n * ∑ v ∈ masses n I, if P v then (1:ℝ) else 0 := by
  rw [etaWhere_eq]
  simp only [sum_apply]
  rw [sum_comm,← sum_filter,mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [avg v (mem_masses.mp (mem_filter.mp hv).1),mul_one]

end Reversals.Color
end

noncomputable section
namespace Reversals.Color
open Finset Virtual
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {n : ℕ}

abbrev Grid (I J : Type) := I × J → ℕ
def row (M : Grid I J) (i : I) := ∑ j, M (i,j)
def col (M : Grid I J) (j : J) := ∑ i, M (i,j)

omit [DecidableEq I] [DecidableEq J] in
theorem sum_col (M : Grid I J) : ∑ j, col M j = ∑ p, M p := by
  simp only [col,Fintype.sum_prod_type]
  rw [sum_comm]

omit [DecidableEq I] [DecidableEq J] in
theorem sum_row (M : Grid I J) : ∑ i, row M i = ∑ p, M p :=
  (Fintype.sum_prod_type M).symm

omit [Fintype I] in
theorem hist_row (x : Fin n → I) (y : Fin n → J) :
    row (hist (fun i => (x i,y i))) = hist x := by
  funext i
  simp only [row,hist,Prod.mk.injEq]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases he : x k = i <;> simp [he]

omit [Fintype J] in
theorem hist_col (x : Fin n → I) (y : Fin n → J) :
    col (hist (fun i => (x i,y i))) = hist y := by
  funext i
  simp only [col,hist,Prod.mk.injEq]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases he : y k = i <;> simp [he]

def joint (n : ℕ) (I J : Type) : (Fin n → I) × (Fin n → J) ≃ (Fin n → I × J) where
  toFun p i := (p.1 i,p.2 i)
  invFun f := (fun i => (f i).1,fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem where_virtual (n : ℕ) (P : (I → ℕ) → Prop) [DecidablePred P] :
    IsVirtual (etaWhere n P) := by
  rw [etaWhere_eq]
  exact sum_virtual _ (fun v _ => eta_virtual n v)

end Reversals.Color
end

namespace Reversals.Young
open ShapesData.Shapes
variable {n a : ℕ} {l : Shape}

def entry (l : Shape) (i : ℕ) := l[i]?.getD 0

@[simp] theorem entry_zero (l : Shape) : entry l 0 = l.headD 0 := by cases l <;> rfl

@[simp] theorem entry_succ (r i : ℕ) (l : Shape) :
    entry (r::l) (i+1) = entry l i := rfl

theorem entry_out {i : ℕ} (h : l.length ≤ i) : entry l i = 0 := by
  simp [entry,List.getElem?_eq_none h]

theorem entry_bound (h : Fits n a l) (i : ℕ) : entry l i ≤ a := by
  by_cases hi : i < l.length
  · rw [entry,List.getElem?_eq_getElem hi]
    exact (cells_total h).2 _ (List.getElem_mem hi)
  · rw [entry_out (Nat.le_of_not_lt hi)]
    exact Nat.zero_le _

theorem ext {v : Shape} (hn : l.length = v.length) (h : ∀ i, entry l i = entry v i) :
    l = v := by
  apply List.ext_getElem hn
  intro i hi hj
  simpa only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
    using h i

theorem height_zero (h : Fits n a l) {p : ℕ} (hp : a < p) : height l p = 0 := by
  induction h with
  | nil => rfl
  | cons _ hc _ ih =>
    have he := ih (lt_of_le_of_lt hc hp)
    simp [height,not_le.mpr (lt_of_le_of_lt hc hp)] at he ⊢
    exact he

theorem height_anti (l : Shape) : Antitone (height l) := by
  intro i j hij
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    by_cases hi : i ≤ r
    · by_cases hj : j ≤ r <;> simp [height,hi,hj] at ih ⊢ <;> omega
    · have hj : ¬ j ≤ r := by omega
      simp [height,hi,hj] at ih ⊢
      exact ih

theorem member_iff (h : Fits n a l) (i j : ℕ) :
    j < entry l i ↔ i < height l (j+1) := by
  induction h generalizing i with
  | nil => simp [entry,height]
  | @cons r b c t _ _ ht ih =>
    by_cases hq : j < r
    · have e : height (r::t) (j+1) = height t (j+1) + 1 := by
        simp [height,show j+1 ≤ r from hq]
      rw [e]
      cases i with
      | zero => simpa using hq
      | succ i => rw [entry_succ,Nat.succ_lt_succ_iff,ih]
    · have hz : height (r::t) (j+1) = 0 := by
        have z := height_zero ht (p:=j+1) (by omega)
        simp [height,show ¬ j+1 ≤ r from hq] at z ⊢
        exact z
      rw [hz]
      have hmax : entry (r::t) i ≤ r := entry_bound (Fits.cons (by omega) le_rfl ht) i
      omega

@[simp] theorem trans_length (l : Shape) : (trans l).length = l.headD 0 := by
  simp [ShapesData.Shapes.trans]

theorem trans_entry (h : Fits n a l) (j : ℕ) : entry (trans l) j = height l (j+1) := by
  by_cases hq : j < l.headD 0
  · simp only [entry,ShapesData.Shapes.trans,List.getElem?_map,List.getElem?_range' hq,
      one_mul,Nat.add_comm 1 j]
    rfl
  rw [entry_out (by rw [trans_length]; omega),height_zero (recapped h (le_refl _)) (by omega)]

theorem trans_head (h : Fits n a l) : (trans l).headD 0 = l.length := by
  rw [← entry_zero,trans_entry h,(shape_height h).1]

theorem slice (h : Fits n a l) (p len b : ℕ) (hp : 1 ≤ p)
    (hn : l.headD 0+1 = p+len) (hb : height l p ≤ b) :
    Fits (leftCells l p) b ((List.range' p len).map (height l)) := by
  induction len generalizing p b with
  | zero =>
    have hl : leftCells l p = 0 := by
      have ha := cells_bound (a:=l.headD 0) (p:=p) (t:=0) l
        (cells_total (recapped h le_rfl)).2 hn
      simpa using ha
    rw [hl]
    exact Fits.nil
  | succ k ih =>
    have pos : 1 ≤ height l p := by
      have he := (member_iff h 0 (p-1)).mp (by rw [entry_zero]; omega)
      rwa [Nat.sub_add_cancel hp] at he
    rw [List.range'_succ,List.map_cons,cells_step l hp]
    exact Fits.cons pos hb (ih (p+1) _ (by omega) (by omega) (height_anti l (by omega)))

theorem trans_fits (h : Fits n a l) : Fits n l.length (trans l) := by
  have e := slice h 1 (l.headD 0) l.length le_rfl (by omega) (shape_height h).1.le
  rwa [(cells_total h).1] at e

theorem trans_invol (h : Fits n a l) : trans (trans l) = l := by
  apply ext (by rw [trans_length,trans_head h])
  intro i
  have e (j : ℕ) : j < entry (trans (trans l)) i ↔ j < entry l i := by
    rw [trans_entry (trans_fits h),← member_iff (trans_fits h),trans_entry h,← member_iff h]
  have e1 := e (entry l i)
  have e2 := e (entry (trans (trans l)) i)
  omega

def transpose (x : CycleType n) := partition (trans_fits (valid x))

@[simp] theorem rows_transpose (x : CycleType n) : rows (transpose x) = trans (rows x) :=
  rows_partition _

@[simp] theorem transpose_transpose (x : CycleType n) : transpose (transpose x) = x := by
  apply rows_inj
  rw [rows_transpose,rows_transpose,trans_invol (valid x)]

end Reversals.Young

namespace Reversals.Young
open ShapesData.Shapes Finset
variable {n a r : ℕ} {l : Shape}

def hookCell (l : Shape) (i j : ℕ) :=
  if j < entry l i then entry l i - j + height l (j+1) - (i+1) else 1

theorem hookCell_pos (h : Fits n a l) (i j : ℕ) : 0 < hookCell l i j := by
  unfold hookCell
  split
  next he => have := (member_iff h i j).mp he; omega
  next => exact Nat.one_pos

theorem hookCell_cons (h : Fits n r l) (i j : ℕ) :
    hookCell (r::l) (i+1) j = hookCell l i j := by
  unfold hookCell
  rw [entry_succ]
  split
  next hc =>
    have hj := lt_of_lt_of_le hc (entry_bound h i)
    have he : height (r::l) (j+1) = height l (j+1)+1 := by
      simp [height,show j+1 ≤ r from hj]
    rw [he]; omega
  next => rfl

theorem hookCell_head (l : Shape) {j : ℕ} (hj : j < r) :
    hookCell (r::l) 0 j = r+1-(1+j)+height l (1+j) := by
  have he : height (r::l) (j+1) = height l (j+1)+1 := by
    simp [height,show j+1 ≤ r from hj]
  simp only [hookCell,entry_zero,List.headD_cons,if_pos hj,he,Nat.add_comm 1 j]
  omega

theorem sweep_prod (l : Shape) (a p t z : ℕ) :
    sweep l a p t z = z * ∏ j ∈ range t, (a+1-(p+j)+height l (p+j)) := by
  induction t generalizing p z with
  | zero => simp [sweep]
  | succ t ih =>
    rw [sweep_step,ih,prod_range_succ']
    simp only [Nat.add_zero,show ∀ j, p+1+j=p+(j+1) by intro j; omega]
    ac_rfl

theorem hooks_step (l : Shape) (hr : r ≤ a) :
    hooks (r::l) = hooks l * ∏ j ∈ range a, hookCell (r::l) 0 j := by
  change sweep l r 1 r (hooks l) = _
  rw [sweep_prod]
  congr 1
  calc
    _ = ∏ j ∈ range r, hookCell (r::l) 0 j :=
       prod_congr rfl (fun _ hj => (hookCell_head l (mem_range.mp hj)).symm)
    _ = _ := prod_subset (range_mono hr) (by
        intro j _ hn
        simp only [hookCell,entry_zero,List.headD_cons,if_neg (mt mem_range.mpr hn)])

theorem hooks_grid (h : Fits n a l) {b : ℕ} (hb : l.length ≤ b) :
    hooks l = ∏ i ∈ range b, ∏ j ∈ range a, hookCell l i j := by
  induction l generalizing n b with
  | nil => simp [hooks,hookCell,entry]
  | cons r l ih =>
    cases h with
    | cons _ hr h =>
      cases b with
      | zero => simp at hb
      | succ b =>
        rw [prod_range_succ',hooks_step l hr,ih (recapped h (le_trans (cap h) hr))
          (by simpa using hb : l.length ≤ b)]
        simp_rw [hookCell_cons h]

theorem hooks_pos (h : Fits n a l) : 0 < hooks l := by
  rw [hooks_grid h le_rfl]
  exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mpr fun j _ => ne_of_gt (hookCell_pos h i j))

def hookProduct (x : CycleType n) := hooks (rows x)

theorem hookProduct_pos (x : CycleType n) : 0 < hookProduct x := hooks_pos (valid x)

end Reversals.Young

noncomputable section
namespace Reversals.Alt
open Color Virtual Finset Equiv Equiv.Perm

abbrev Vec (d : ℕ) := Fin d → ℕ
abbrev Mat (d : ℕ) := Grid (Fin d) (Fin d)
abbrev Term (d : ℕ) := G d × Mat d
variable {d n : ℕ}

def target (a : Vec d) (σ : G d) (v : Vec d) := ∀ i : Fin d, v i + i.val = a i + (σ i).val
instance (a : Vec d) (σ : G d) : DecidablePred (target a σ) := fun v => by
  unfold target; infer_instance

def eps (σ : G d) : ℝ := ((sign σ : ℤ) : ℝ)
@[simp] theorem eps_one : eps (1 : G d) = 1 := by simp [eps]
theorem eps_swap (σ : G d) {i j : Fin d} (h : i ≠ j) :
    eps (σ * swap i j) = -eps σ := by
  simp [eps,map_mul,sign_swap h]

theorem eps_cases (σ : G d) : eps σ = 1 ∨ eps σ = -1 := by
  rcases Int.units_eq_one_or (sign σ) with h|h <;> simp [eps,h]

theorem target_sum {a v : Vec d} {σ : G d} (h : target a σ v) : ∑ i, v i = ∑ i, a i := by
  have e := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ Fin.val] at e
  exact Nat.add_right_cancel e

def chi (n : ℕ) (a : Vec d) : ClassFun ℝ n :=
  ∑ σ : G d, eps σ • etaWhere n (target a σ)

theorem chi_apply (a : Vec d) (g : G n) :
    chi n a g = ∑ σ : G d, eps σ * etaWhere n (target a σ) g := by
  simp [chi,sum_apply]

theorem chi_virtual (n : ℕ) (a : Vec d) : IsVirtual (chi n a) := by
  apply sum_virtual
  intro σ _
  rcases eps_cases σ with h|h
  · rw [h,one_smul]
    exact where_virtual _ _
  · rw [h,neg_smul,one_smul]
    exact negative (where_virtual _ _)

theorem product (P Q : Vec d → Prop) [DecidablePred P] [DecidablePred Q] (g : G n) :
    etaWhere n P g * etaWhere n Q g =
      etaWhere n (fun M : Mat d => P (row M) ∧ Q (col M)) g := by
  unfold etaWhere
  rw [sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (joint n (Fin d) (Fin d))
  rintro ⟨x,y⟩
  let e := joint n (Fin d) (Fin d)
  have he : e (x,y) ∘ g = e (x,y) ↔ x ∘ g = x ∧ y ∘ g = y := by
    change e (x ∘ g,y ∘ g) = e (x,y) ↔ _
    rw [e.injective.eq_iff,Prod.mk.injEq]
  have h1 : row (hist (e (x,y))) = hist x := hist_row x y
  have h2 : col (hist (e (x,y))) = hist y := hist_col x y
  dsimp only [e] at he h1 h2
  simp only [he,h1,h2,ite_mul,one_mul,zero_mul,← ite_and,and_assoc,and_left_comm,and_comm]

theorem gram (n : ℕ) (P Q : Vec d → Prop) [DecidablePred P] [DecidablePred Q] :
    pair (etaWhere n P) (etaWhere n Q) =
      ∑ M ∈ masses n (Fin d × Fin d), if P (row M) ∧ Q (col M) then (1:ℝ) else 0 := by
  rw [pair]
  simp_rw [product P Q]
  rw [avg_where,inv_mul_cancel_left₀ order_ne]

theorem pair_left {I : Type} [Fintype I] (f : I → ClassFun ℝ n) (c : I → ℝ)
    (y : ClassFun ℝ n) : pair (∑ i, c i • f i) y = ∑ i, c i * pair (f i) y := by
  simp only [pair,sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  conv_lhs => rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc,← mul_sum]
  ring

def good (a b : Vec d) (τ : G d) (z : Term d) :=
  target a z.1 (row z.2) ∧ target b τ (col z.2)

instance (a b : Vec d) (τ : G d) : DecidablePred (good a b τ) := fun z => by
  unfold good; infer_instance

def terms (n : ℕ) (a b : Vec d) (τ : G d) :=
  (univ ×ˢ masses n (Fin d × Fin d)).filter (good a b τ)

@[simp] theorem mem_terms {a b : Vec d} {τ : G d} {z : Term d} :
    z ∈ terms n a b τ ↔ (∑ p, z.2 p) = n ∧ good a b τ z := by
  simp only [terms,mem_filter,mem_product,mem_univ,true_and,mem_masses]

def signed (s : Finset (Term d)) := ∑ z ∈ s, eps z.1

theorem chi_pair (n : ℕ) (a b : Vec d) (τ : G d) :
    pair (chi n a) (etaWhere n (target b τ)) = signed (terms n a b τ) := by
  rw [chi,pair_left,signed,terms,sum_filter,sum_product]
  apply sum_congr rfl
  intro σ _
  rw [gram,mul_sum]
  simp [good,mul_ite]

theorem chi_gram (n : ℕ) (a b : Vec d) :
    pair (chi n a) (chi n b) = ∑ τ, eps τ * signed (terms n a b τ) := by
  rw [Virtual.comm]
  unfold chi
  rw [pair_left]
  apply sum_congr rfl
  intro τ _
  rw [Virtual.comm]
  exact congrArg (fun t => eps τ*t) (chi_pair n a b τ)

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Color Finset Equiv Equiv.Perm
variable {d n : ℕ} {a b : Vec d} {z : Term d} {σ τ : G d} {k i : Fin d}

def locked (a : Vec d) (τ : G d) (m : ℕ) (z : Term d) :=
  ∀ j : Fin d, j.val < m → z.1 j = j ∧ τ j = j ∧
    ∀ r, z.2 (r,j) = if r = j then a j else 0

instance (a : Vec d) (τ : G d) (m : ℕ) : DecidablePred (locked a τ m) :=
  fun z => by unfold locked; infer_instance

def stage (n : ℕ) (a b : Vec d) (τ : G d) (m : ℕ) :=
  (terms n a b τ).filter (locked a τ m)

@[simp] theorem mem_stage {m : ℕ} : z ∈ stage n a b τ m ↔
    z ∈ terms n a b τ ∧ locked a τ m z := mem_filter

@[simp] theorem stage_zero (n : ℕ) (a b : Vec d) (τ : G d) :
    stage n a b τ 0 = terms n a b τ := by
  ext z
  simp [locked]

theorem perm_lower {σ : G d} (hf : ∀ j : Fin d, j.val < k.val → σ j = j) (hi : k ≤ i) :
    k ≤ σ i := by
  by_contra! h
  have he := σ.injective (hf (σ i) h)
  exact (ne_of_lt (lt_of_lt_of_le h hi)) he

def rest (M : Mat d) (k i : Fin d) := ∑ j ∈ univ.erase k, M (i,j)
def bound (a : Vec d) (M : Mat d) (k : Fin d) : Vec d := fun i =>
  if i < k then i.val else max k.val (i.val + rest M k i - a i)

theorem split_row (M : Mat d) (k i : Fin d) :
    rest M k i + M (i,k) = row M i := sum_erase_add _ (fun j => M (i,j)) (mem_univ k)

theorem row_eq (hz : z ∈ stage n a b τ k.val) (i : Fin d) :
    rest z.2 k i + z.2 (i,k) + i.val = a i + (z.1 i).val := by
  rw [split_row]
  exact (mem_terms.mp (mem_stage.mp hz).1).2.1 i

theorem col_eq (hz : z ∈ stage n a b τ k.val) (j : Fin d) :
    col z.2 j + j.val = b j + (τ j).val :=
  (mem_terms.mp (mem_stage.mp hz).1).2.2 j

theorem lower (hz : z ∈ stage n a b τ k.val) (i : Fin d) :
    bound a z.2 k i ≤ (z.1 i).val := by
  have h := (mem_stage.mp hz).2
  by_cases hi : i < k
  · simp only [bound,if_pos hi,(h i hi).1,le_refl]
  have he := row_eq hz i
  have hm : k ≤ z.1 i := perm_lower (fun j hj => (h j hj).1) (le_of_not_gt hi)
  rw [bound,if_neg hi]
  omega

theorem fit_of_lower (hz : z ∈ stage n a b τ k.val)
    (hl : ∀ i, bound a z.2 k i ≤ (σ i).val) (i : Fin d) :
    i.val + rest z.2 k i ≤ a i + (σ i).val := by
  have he := row_eq hz i
  specialize hl i
  rw [bound] at hl
  split at hl
  next hi =>
    rw [((mem_stage.mp hz).2 i hi).1] at he
    omega
  next => omega

theorem equal_bound {v : Vec d} {σ : G d} (h : Function.Injective v)
    (hl : ∀ i, v i ≤ (σ i).val) : ∀ i, v i = (σ i).val := by
  let f : Fin d → Fin d := fun i => ⟨v i,lt_of_le_of_lt (hl i) (σ i).isLt⟩
  have hf : Function.Injective f := fun i j he => h (congrArg Fin.val he)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have ht : (∑ i, v i) = ∑ i, (σ i).val :=
    (Equiv.sum_comp e Fin.val).trans (Equiv.sum_comp σ Fin.val).symm
  intro i
  exact (sum_eq_sum_iff_of_le (fun j _ => hl j)).mp ht i (mem_univ _)

theorem diag_forced (ha : Antitone a) (hk : a k ≤ b k)
    (hz : z ∈ stage n a b τ k.val) (hinj : Function.Injective (bound a z.2 k)) :
    a k = b k ∧ locked a τ (k.val+1) z := by
  have h := (mem_stage.mp hz).2
  have he := equal_bound hinj (lower hz)
  let p := z.1.symm k
  have hp : z.1 p = k := z.1.apply_symm_apply _
  have hp' : k ≤ p := by
    by_contra! hlt
    exact hlt.ne ((h p hlt).1.symm.trans hp)
  have hz0 (i : Fin d) (hi : i ≠ p) : z.2 (i,k) = 0 := by
    have hu := row_eq hz i
    by_cases hi' : i < k
    · have ht := (h i hi').2.2 i
      rw [if_pos rfl] at ht
      have hu' : z.2 (i,i) ≤ rest z.2 k i := single_le_sum
        (f:=fun j => z.2 (i,j)) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hi'.ne,mem_univ i⟩)
      rw [(h i hi').1] at hu
      omega
    have ht : k < z.1 i :=
      lt_of_le_of_ne (perm_lower (fun j hj => (h j hj).1) (le_of_not_gt hi'))
        (fun eq => hi (z.1.injective (eq.symm.trans hp.symm)))
    have hb := he i
    rw [bound,if_neg hi'] at hb
    omega
  have hcol := col_eq hz k
  rw [col,sum_eq_single_of_mem p (mem_univ p) (fun i _ => hz0 i)] at hcol
  have hr := row_eq hz p
  rw [hp] at hr
  have ht : k ≤ τ k := perm_lower (fun j hj => (h j hj).2.1) le_rfl
  have hweak := ha hp'
  have heq : p = k := by omega
  have hτ : τ k = k := by omega
  have hval : z.2 (p,k) = a k := by omega
  refine ⟨by omega,?_⟩
  intro j hj
  by_cases eq : j = k
  · subst j
    refine ⟨heq ▸ hp,hτ,?_⟩
    intro i
    by_cases hh : i = p
    · rw [hh,if_pos heq,hval]
    · rw [hz0 i hh,if_neg (by omega)]
  exact h j (by omega)

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Color Equiv Equiv.Perm Finset
variable {d n : ℕ} {a b : Vec d} {z : Term d} {σ τ : G d} {k i : Fin d}

theorem swap_exists (v : Vec d) (h : ¬Function.Injective v) :
    ∃ σ : G d, ∃ i j : Fin d, i ≠ j ∧ v i = v j ∧ σ = swap i j := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,j,he,hn⟩ := h
  exact ⟨_,i,j,hn,he,rfl⟩

open scoped Classical in
def flip (v : Vec d) : G d :=
  if h : ¬Function.Injective v then (swap_exists v h).choose else 1

theorem flip_spec (v : Vec d) (h : ¬Function.Injective v) :
    ∃ i j : Fin d, i ≠ j ∧ v i = v j ∧ flip v = swap i j := by
  rw [flip,dif_pos h]
  exact (swap_exists v h).choose_spec

theorem flip_sq (v : Vec d) : flip v * flip v = 1 := by
  by_cases h : Function.Injective v
  · simp [flip,h]
  obtain ⟨i,j,_,_,he⟩ := flip_spec v h
  rw [he,swap_mul_self]

theorem flip_preserves (v : Vec d) (t : Fin d) : v (flip v t) = v t := by
  by_cases h : Function.Injective v
  · simp [flip,h]
  obtain ⟨i,j,_,hij,he⟩ := flip_spec v h
  rw [he]
  by_cases h1 : t = i
  · rw [h1,swap_apply_left,hij]
  by_cases h2 : t = j
  · rw [h2,swap_apply_right,hij]
  rw [swap_apply_of_ne_of_ne h1 h2]

theorem flip_early (M : Mat d) (a : Vec d) (hi : i < k) :
    flip (bound a M k) i = i := by
  have he := flip_preserves (bound a M k) i
  generalize flip (bound a M k) i = j at *
  rw [bound,bound,if_pos hi] at he
  split at he <;> omega

def fill (a : Vec d) (k : Fin d) (M : Mat d) (σ : G d) : Mat d := fun p =>
  if p.2 = k then a p.1 + (σ p.1).val - (p.1.val + rest M k p.1) else M p

theorem fill_rest (a : Vec d) (k : Fin d) (M : Mat d) (σ : G d) (i : Fin d) :
    rest (fill a k M σ) k i = rest M k i := by
  apply sum_congr rfl
  intro j hj
  simp only [fill,if_neg (mem_erase.mp hj).1]

theorem fill_bound (a : Vec d) (k : Fin d) (M : Mat d) (σ : G d) :
    bound a (fill a k M σ) k = bound a M k := by
  funext i
  rw [bound,bound,fill_rest]

theorem fill_twice (hz : z ∈ stage n a b τ k.val) (σ : G d) :
    fill a k (fill a k z.2 σ) z.1 = z.2 := by
  funext p
  obtain ⟨i,j⟩ := p
  by_cases he : j = k
  · subst j
    simp only [fill,if_pos rfl,ite_true]
    have hr := fill_rest a k z.2 σ i
    rw [hr]
    have := row_eq hz i
    omega
  simp [fill,he]

theorem fill_valid (hz : z ∈ stage n a b τ k.val)
    (hl : ∀ i, bound a z.2 k i ≤ (σ i).val) (hf : ∀ i, i < k → σ i = i) :
    (σ,fill a k z.2 σ) ∈ stage n a b τ k.val := by
  let M := fill a k z.2 σ
  obtain ⟨ht,h0⟩ := mem_stage.mp hz
  obtain ⟨hs,hr,hc⟩ := mem_terms.mp ht
  have ha : ∑ i, a i = n := by rw [← target_sum hr,sum_row,hs]
  have hd : target a σ (row M) := by
    intro i
    have hi := fit_of_lower hz hl i
    rw [← split_row M k i]
    unfold M
    rw [fill_rest]
    simp only [fill,if_pos rfl,ite_true]
    omega
  have hm : ∑ p, M p = n := by rw [← sum_row,target_sum hd,ha]
  have he (j : Fin d) (hj : j ≠ k) : col M j = col z.2 j := by simp [col,M,fill,hj]
  have hg : col M k = col z.2 k := by
    have h1 := sum_erase_add univ (col M) (mem_univ k)
    have h2 := sum_erase_add univ (col z.2) (mem_univ k)
    rw [sum_col,hm] at h1
    rw [sum_col,hs] at h2
    have hu : ∑ j ∈ univ.erase k, col M j = ∑ j ∈ univ.erase k, col z.2 j :=
      sum_congr rfl fun j hj => he j (mem_erase.mp hj).1
    omega
  have hcol : col M = col z.2 := by
    funext j
    by_cases h : j = k
    · rwa [h]
    exact he _ h
  refine mem_stage.mpr ⟨mem_terms.mpr ⟨hm,hd,?_⟩,?_⟩
  · change target b τ (col M)
    rwa [hcol]
  · intro j hj
    refine ⟨hf j hj,(h0 j hj).2.1,?_⟩
    intro i
    simp only [fill,if_neg (show j ≠ k from Fin.ne_of_lt hj)]
    exact (h0 j hj).2.2 i

def mate (a : Vec d) (k : Fin d) (z : Term d) : Term d :=
  let σ := z.1 * flip (bound a z.2 k)
  (σ,fill a k z.2 σ)

theorem mate_valid (hz : z ∈ stage n a b τ k.val) :
    mate a k z ∈ stage n a b τ k.val := by
  apply fill_valid hz
  · intro i
    exact (flip_preserves _ _).symm.trans_le (lower hz _)
  · intro i hi
    rw [mul_apply,flip_early _ _ hi]
    exact ((mem_stage.mp hz).2 i hi).1

theorem mate_twice (hz : z ∈ stage n a b τ k.val) : mate a k (mate a k z) = z := by
  simp only [mate,fill_bound,mul_assoc,flip_sq,mul_one,fill_twice hz]

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Color Finset Equiv Equiv.Perm
variable {d n : ℕ} {a b : Vec d} {z : Term d} {τ : G d} {k i : Fin d}

theorem bound_unique (hz : z ∈ stage n a b τ k.val)
    (hl : locked a τ (k.val+1) z) : Function.Injective (bound a z.2 k) := by
  have h (i : Fin d) : bound a z.2 k i = (z.1 i).val := by
    apply le_antisymm (lower hz i)
    by_cases hi : i < k
    · simp only [bound,if_pos hi,(hl i (by omega)).1,le_refl]
    by_cases he : i = k
    · subst i
      have eq := (hl k (by omega)).1
      rw [eq,bound,if_neg hi]
      exact le_max_left _ _
    have hm := (hl k (by omega)).2.2 i
    rw [if_neg he] at hm
    have hr := row_eq hz i
    rw [bound,if_neg hi]
    omega
  intro i j he
  rw [h i,h j] at he
  exact z.1.injective (Fin.ext he)

theorem inclusion (n : ℕ) (a b : Vec d) (τ : G d) (k : Fin d) :
    stage n a b τ (k.val+1) ⊆ stage n a b τ k.val := by
  intro z hz
  have h := mem_stage.mp hz
  exact mem_stage.mpr ⟨h.1,fun j hj => h.2 j (by omega)⟩

theorem survivors (ha : Antitone a) (hk : a k ≤ b k)
    (hz : z ∈ stage n a b τ k.val) :
    z ∈ stage n a b τ (k.val+1) ↔ Function.Injective (bound a z.2 k) := by
  constructor
  · exact fun hl => bound_unique hz (mem_stage.mp hl).2
  · exact fun h => mem_stage.mpr ⟨(mem_stage.mp hz).1,(diag_forced ha hk hz h).2⟩

theorem cancel_column (n : ℕ) (τ : G d) (ha : Antitone a) (hk : a k ≤ b k) :
    signed (stage n a b τ k.val \ stage n a b τ (k.val+1)) = 0 := by
  have fail {z : Term d}
      (h : z ∈ stage n a b τ k.val \ stage n a b τ (k.val+1)) :
      ¬ Function.Injective (bound a z.2 k) :=
    mt (survivors ha hk (mem_sdiff.mp h).1).mpr (mem_sdiff.mp h).2
  have hw (z : Term d) (h : z ∈ stage n a b τ k.val \ stage n a b τ (k.val+1)) :
      eps (mate a k z).1 = -eps z.1 := by
    obtain ⟨u,v,hn,_,he⟩ := flip_spec _ (fail h)
    simp only [mate,he,eps_swap z.1 hn]
  unfold signed
  apply sum_involution (fun z _ => mate a k z)
  · intro z hz
    rw [hw z hz,add_neg_cancel]
  · intro z hz hn he
    have ht := hw z hz
    rw [he] at ht
    exact hn (by linarith)
  · intro z hz
    have hm := mate_valid (mem_sdiff.mp hz).1
    apply mem_sdiff.mpr
    refine ⟨hm,?_⟩
    rw [survivors ha hk hm]
    simp only [mate,fill_bound]
    exact fail hz
  · intro z hz
    exact mate_twice (mem_sdiff.mp hz).1

theorem step (n : ℕ) (τ : G d) (ha : Antitone a) (hk : a k ≤ b k) :
    signed (stage n a b τ k.val) = signed (stage n a b τ (k.val+1)) := by
  have h := sum_sdiff (f:=fun z : Term d => eps z.1) (inclusion n a b τ k)
  rw [show (∑ z ∈ stage n a b τ k.val \ stage n a b τ (k.val+1), eps z.1) = 0 from
    cancel_column n τ ha hk,zero_add] at h
  exact h.symm

theorem reduce_to (n : ℕ) (τ : G d) (ha : Antitone a)
    (m : ℕ) (hm : m ≤ d) (he : ∀ j : Fin d, j.val < m → a j ≤ b j) :
    signed (terms n a b τ) = signed (stage n a b τ m) := by
  induction m with
  | zero => rw [stage_zero]
  | succ m ih =>
    rw [ih (by omega) (fun j hj => he j (by omega))]
    exact step n τ ha (he ⟨m,hm⟩ (by simp))

theorem triangular (n : ℕ) (τ : G d) (ha : Antitone a)
    (hk : a k < b k) (he : ∀ j : Fin d, j < k → a j = b j) :
    signed (terms n a b τ) = 0 := by
  rw [reduce_to n τ ha k.val k.isLt.le (fun j hj => (he j hj).le),step n τ ha hk.le]
  apply sum_eq_zero
  intro z hz
  have h := inclusion _ _ _ _ _ hz
  have ht := (diag_forced ha hk.le h ((survivors ha hk.le h).mp hz)).1
  exact (hk.ne ht).elim

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Color Virtual Finset Equiv Equiv.Perm
variable {d n : ℕ} {a b : Vec d} {z : Term d} {τ : G d} {k : Fin d}

def diagonal (a : Vec d) : Mat d := fun p => if p.1 = p.2 then a p.2 else 0

@[simp] theorem row_diag (a : Vec d) : row (diagonal a) = a := by
  funext i; simp [diagonal,row]

@[simp] theorem col_diag (a : Vec d) : col (diagonal a) = a := by
  funext i; simp [diagonal,col]

theorem end_mem (hn : ∑ j, a j = n) :
    z ∈ stage n a a τ d ↔ τ = 1 ∧ z = (1,diagonal a) := by
  constructor
  · intro hz
    have h (i : Fin d) := (mem_stage.mp hz).2 i i.isLt
    refine ⟨Equiv.ext (fun j => (h j).2.1),Prod.ext (Equiv.ext (fun j => (h j).1)) ?_⟩
    funext p
    exact (h p.2).2.2 p.1
  · rintro ⟨rfl,rfl⟩
    rw [mem_stage,mem_terms]
    simp only [← sum_row,row_diag,col_diag,hn,good,target,one_apply,true_and]
    exact ⟨⟨fun _ => trivial,fun _ => trivial⟩,fun _ _ => ⟨rfl,rfl,fun _ => rfl⟩⟩

theorem axis (τ : G d) (ha : Antitone a) (hn : ∑ j, a j = n) :
    signed (terms n a a τ) = if τ = 1 then 1 else 0 := by
  rw [reduce_to n τ ha d le_rfl (fun _ _ => le_rfl)]
  by_cases h : τ = 1
  · have he : stage n a a τ d = {(1,diagonal a)} := by
      ext z; rw [end_mem hn,mem_singleton]; simp [h]
    rw [he]; simp [h,signed]
  · have he : stage n a a τ d = ∅ := by
      ext z; rw [end_mem hn]; simp [h]
    rw [he]; simp [h,signed]

theorem norm (ha : Antitone a) (hn : ∑ j, a j = n) :
    pair (chi n a) (chi n a) = 1 := by
  rw [chi_gram]
  simp_rw [fun τ => axis τ ha hn]
  simp [mul_ite]

theorem above (n : ℕ) (ha : Antitone a) (hk : a k < b k)
    (he : ∀ j : Fin d, j < k → a j = b j) :
    pair (chi n a) (chi n b) = 0 := by
  rw [chi_gram]
  exact sum_eq_zero fun τ _ => by rw [triangular n τ ha hk he,mul_zero]

theorem orthogonal (ha : Antitone a) (hb : Antitone b) (hn : ∑ j, a j = n) :
    pair (chi n a) (chi n b) = if a = b then 1 else 0 := by
  by_cases he : a = b
  · subst b; rw [if_pos rfl,norm ha hn]
  rw [if_neg he]
  let s := univ.filter fun i => a i ≠ b i
  have hs : s.Nonempty := by
    by_contra! hx
    apply he
    funext i
    by_contra hz
    have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,hz⟩
    exact hx ⟨i,hi⟩
  let k := s.min' hs
  have hk := (mem_filter.mp (s.min'_mem hs)).2
  have h0 (j : Fin d) (hj : j < k) : a j = b j := by
    by_contra hv
    exact (not_le_of_gt hj) (s.min'_le _ (mem_filter.mpr ⟨mem_univ _,hv⟩))
  rcases lt_or_gt_of_ne hk with hl|hl
  · exact above _ ha hl h0
  rw [Virtual.comm]
  exact above _ hb hl (fun j hj => (h0 j hj).symm)

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open CategoryTheory Color Virtual Young ShapesData.Shapes Finset Equiv Equiv.Perm
variable {n d : ℕ} {a : Vec d}

theorem target_one (a v : Vec d) : target a 1 v ↔ v = a := by
  simp only [target,one_apply,Nat.add_right_cancel_iff,funext_iff]

theorem eta_base (n : ℕ) (a : Vec d) :
    etaWhere n (target a 1) = eta n a := by
  funext g
  simp only [etaWhere,eta,target_one]

theorem paired (ha : Antitone a) (hn : ∑ j, a j = n) :
    pair (chi n a) (eta n a) = 1 := by
  rw [← eta_base,chi_pair,axis _ ha hn,if_pos rfl]

theorem honest (ha : Antitone a) (hn : ∑ j, a j = n) :
    ∃ V : FDRep ℝ (G n), Module.finrank ℝ (V ⟶ V) = 1 ∧
      chi n a = V.character := by
  obtain ⟨V,hV,h|h⟩ := unit_row (chi_virtual n a) (norm ha hn)
  · exact ⟨V,hV,h⟩
  have he := paired ha hn
  let W := FDRep.of (Representation.ofMulAction ℝ (G n) (words n a))
  rw [h,eta_char] at he
  have hz : pair (-V.character) W.character = -pair V.character W.character := by
    simp [pair,neg_mul,sum_neg_distrib]
  rw [hz,hom_rank] at he
  have hb : 0 ≤ (Module.finrank ℝ (V ⟶ W):ℝ) := Nat.cast_nonneg _
  linarith

theorem positive (ha : Antitone a) (hn : ∑ j, a j = n) : 0 < chi n a 1 := by
  obtain ⟨V,hV,h⟩ := honest ha hn
  rw [h]
  exact lt_of_le_of_ne (by rw [FDRep.char_one]; exact Nat.cast_nonneg _) (deg_ne hV).symm

def vector (x : CycleType n) : Vec (n+1) := fun j => entry (rows x) j.val

theorem entry_anti {l : Shape} {s c : ℕ} (h : Fits s c l) : Antitone (entry l) := by
  intro i j hij
  by_contra! he
  have ht := (member_iff h j (entry l i)).mp he
  exact (lt_irrefl _) ((member_iff h i _).mpr (lt_of_le_of_lt hij ht))

theorem entry_sum (l : Shape) {m : ℕ} (h : l.length ≤ m) :
    ∑ j ∈ range m, entry l j = l.sum := by
  induction l generalizing m with
  | nil => simp [entry]
  | cons r l ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      rw [sum_range_succ']
      simp only [entry_succ,entry_zero,List.headD_cons,List.sum_cons]
      rw [ih (by simpa using h),add_comm]

theorem vector_anti (x : CycleType n) : Antitone (vector x) :=
  fun _ _ h => entry_anti (valid x) h

theorem vector_sum (x : CycleType n) : ∑ i, vector x i = n := by
  have h := (shape_height (valid x)).2
  rw [show (∑ i, vector x i) = ∑ j ∈ range (n+1), entry (rows x) j from
    Fin.sum_univ_eq_sum_range _ _,entry_sum _ (by omega),total_rows (valid x)]

theorem vector_inj : Function.Injective (vector (n:=n)) := by
  intro x y h
  have he (i : ℕ) : entry (rows x) i = entry (rows y) i := by
    by_cases hi : i < n+1
    · exact congrFun h ⟨i,hi⟩
    have hx := (shape_height (valid x)).2
    have hy := (shape_height (valid y)).2
    rw [entry_out (by omega : (rows x).length ≤ i),entry_out (by omega)]
  have hlen (i : ℕ) : i < (rows x).length ↔ i < (rows y).length := by
    rw [← (shape_height (valid x)).1,← (shape_height (valid y)).1,
      ← member_iff (valid x) i 0,← member_iff (valid y) i 0,he]
  apply rows_inj
  apply Young.ext _ he
  have hu := hlen (rows x).length
  have hv := hlen (rows y).length
  omega

def irrep (x : CycleType n) := chi n (vector x)

theorem ortho_partition (x y : CycleType n) :
    pair (irrep x) (irrep y) = if x = y then 1 else 0 := by
  simp only [irrep,orthogonal (vector_anti x) (vector_anti y) (vector_sum x),vector_inj.eq_iff]

def natural (n : ℕ) : Detect.Spectrum ℝ n :=
  spectrum irrep (fun i => chi_virtual n (vector i)) ortho_partition
    (fun i => positive (vector_anti i) (vector_sum i))

theorem natural_char (x : CycleType n) (g : G n) : (natural n).χ x g = irrep x g := rfl

end Reversals.Alt
end
