import Reversals.Base.Characters
import Mathlib.GroupTheory.Perm.DomMulAct

/-! # Sign twist and conjugate partitions -/

set_option autoImplicit false

noncomputable section
namespace Reversals.Alt
open Color Finset Equiv Equiv.Perm
variable {n d : ℕ} {I : Type} {x y : Fin n → I}

theorem swap_fixes (x : Fin n → I) {i j : Fin n} : x ∘ swap i j = x ↔ x i = x j := by
  constructor
  · intro h
    simpa using (congrFun h i).symm
  intro h
  funext k
  by_cases hi : k = i
  · simp [hi,h]
  by_cases hj : k = j
  · simp [hj,h]
  simp [swap_apply_of_ne_of_ne hi hj]

theorem joint_sub {t g : G n} (hi : Function.Injective (fun i => (x i,y i)))
    (hx : x ∘ (t*g : G n) = x) (hy : y ∘ g = y) : g.support ⊆ t.support := by
  intro j hj
  rw [mem_support] at hj ⊢
  intro ht
  have ha := congrFun hx (g⁻¹ j)
  have hb := congrFun hy (g⁻¹ j)
  simp only [Function.comp_apply,mul_apply,apply_inv_self,ht] at ha hb
  have he : j = g⁻¹ j := hi (Prod.ext ha hb)
  exact hj ((congrArg g he).trans (apply_inv_self _ _))

variable [DecidableEq I]

def cost (x y : Fin n → I) (t : G n) : ℝ :=
  ∑ g : G n, if x ∘ (t*g : G n) = x ∧ y ∘ g = y then eps g else 0

theorem repeated (hn : ¬ Function.Injective (fun i => (x i,y i))) (t : G n) :
    cost x y t = 0 := by
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨i,j,h,he⟩ := hn
  have hx := (swap_fixes x).mpr (congrArg Prod.fst h)
  have hy := (swap_fixes y).mpr (congrArg Prod.snd h)
  have test (z : Fin n → I) (hz : z ∘ swap i j = z) (g : G n) :
      z ∘ (g * swap i j : G n) = z ↔ z ∘ g = z := by
    constructor
    · intro ha
      have hh := congrArg (fun w : Fin n → I => w ∘ swap i j) ha
      change z ∘ ((g * swap i j) * swap i j : G n) = z ∘ swap i j at hh
      rwa [mul_assoc,swap_mul_self,mul_one,hz] at hh
    · intro ha
      change (z ∘ g) ∘ swap i j = z
      rw [ha,hz]
  have ho : cost x y t = -cost x y t := by
    unfold cost
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.mulRight (swap i j))
    intro g
    simp only [Equiv.coe_mulRight,← mul_assoc t g (swap i j),test x hx,test y hy,eps_swap g he]
    split <;> simp
  linarith

theorem cost_one (hi : Function.Injective (fun i => (x i,y i))) :
    cost x y 1 = 1 := by
  rw [cost,sum_eq_single_of_mem 1 (mem_univ _)]
  · simp
  · intro g _ hn
    split
    next h =>
      have hs := joint_sub hi h.1 h.2
      have he : g.support = ∅ := by simpa using hs
      exact (hn (support_eq_empty_iff.mp he)).elim
    next => rfl

end Reversals.Alt
end

noncomputable section
namespace Reversals.Color
open Finset Virtual
variable {n : ℕ} {I : Type} [DecidableEq I] [Fintype I]

theorem fixed_sum (w : Fin n → I) :
    (∑ g : G n, if w ∘ g = w then (1:ℝ) else 0) =
    ∏ i, ((hist w i).factorial:ℝ) := by
  rw [sum_boole,← Fintype.card_subtype,DomMulAct.stabilizer_card]
  simp only [hist_card,Nat.cast_prod]

theorem factorial (v : I → ℕ) (h : ∑ i, v i = n) :
    eta n v 1 * (∏ i, ((v i).factorial:ℝ)) = (n.factorial:ℝ) := by
  rw [← groupOrder_eq,← avg v h]
  unfold eta
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (g:G n) (w:Fin n → I) =>
    if hist w = v ∧ w ∘ g = w then (1:ℝ) else 0),sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases he : hist w = v
  · subst v
    simp only [true_and,Equiv.Perm.coe_one,Function.comp_id,if_true,one_mul]
    exact (fixed_sum w).symm
  simp [he]

end Reversals.Color

namespace Reversals.Alt
open Finset Color
variable {d n : ℕ} {a : Vec d}

def base (a : Vec d) : Vec d := fun i => a i + i.rev.val
def facts (p : Vec d) : ℝ := ∏ i, ((p i).factorial:ℝ)
def deltaTerm (p : Vec d) (σ : G d) : ℝ :=
  ∏ i, ((p i).descFactorial (σ i).rev.val:ℝ)

theorem base_strict (ha : Antitone a) : StrictAnti (base a) := by
  intro i j hij
  have he := ha hij.le
  simp only [base,Fin.val_rev]
  omega

theorem target_base (a v : Vec d) (σ : G d) :
    target a σ v ↔ ∀ i, v i + (σ i).rev.val = base a i := by
  simp only [target,base,Fin.val_rev]
  apply forall_congr'
  intro i
  omega

theorem target_eta {σ : G d} {v : Vec d} (h : target a σ v) :
    etaWhere n (target a σ) = eta n v := by
  have he (u : Vec d) : target a σ u ↔ u = v := by
    constructor
    · intro hu; funext i
      exact Nat.add_right_cancel ((hu i).trans (h i).symm)
    · rintro rfl; exact h
  funext g
  simp only [etaWhere,eta,he]

theorem target_facts {σ : G d} {v : Vec d} (h : target a σ v) :
    facts v * deltaTerm (base a) σ = facts (base a) := by
  rw [facts,deltaTerm,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← Nat.cast_mul]
  have he := (target_base _ _ _).mp h i
  nth_rw 1 [show v i = base a i - (σ i).rev.val by omega]
  rw [Nat.factorial_mul_descFactorial (by omega)]

theorem target_count (σ : G d) (hn : ∑ i, a i = n) :
    etaWhere n (target a σ) 1 * facts (base a) =
    (n.factorial:ℝ) * deltaTerm (base a) σ := by
  by_cases he : ∀ i, (σ i).rev.val ≤ base a i
  · let v : Vec d := fun i => base a i - (σ i).rev.val
    have ht : target a σ v := (target_base _ _ _).mpr (fun i => Nat.sub_add_cancel (he i))
    rw [target_eta ht,← target_facts ht,← mul_assoc,show eta n v 1 * facts v = _ from
      Color.factorial v ((target_sum ht).trans hn)]
  · push_neg at he
    obtain ⟨i,hi⟩ := he
    have hz : deltaTerm (base a) σ = 0 :=
      prod_eq_zero (mem_univ i) (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi,Nat.cast_zero])
    have hf (v : Vec d) : ¬target a σ v := by
      intro ht
      have hm := (target_base _ _ _).mp ht i
      omega
    simp [hz,etaWhere,hf]

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Color Finset Equiv Equiv.Perm Virtual
variable {n d : ℕ} {I : Type} [DecidableEq I]

def thin {I : Type} (v : I → ℕ) := ∀ i, v i ≤ 1
instance {I : Type} [Fintype I] (v : I → ℕ) : Decidable (thin v) := by unfold thin; infer_instance

theorem thin_iff (x : Fin n → I) : thin (hist x) ↔ Function.Injective x := by
  simp only [thin,hist_card,Fintype.card_le_one_iff_subsingleton]
  constructor
  · intro h i j he
    exact congrArg Subtype.val ((h (x j)).elim ⟨i,he⟩ ⟨j,rfl⟩)
  · intro h k
    exact ⟨fun i j => Subtype.ext (h (i.property.trans j.property.symm))⟩

def value (L : ClassFun ℝ n) (x y : Fin n → Fin d) :=
  ∑ t, L t * cost x y t

def Rule (L : ClassFun ℝ n) (F : Vec d → Vec d → ℝ) :=
  ∀ x y : Fin n → Fin d, Function.Injective (fun i => (x i,y i)) →
    value L x y = F (hist x) (hist y)

def identity (n : ℕ) : ClassFun ℝ n := fun t => if t = 1 then 1 else 0

theorem rule_id (n d : ℕ) : Rule (identity n) (fun _ _ : Vec d => 1) := by
  intro x y h
  simp [value,identity,ite_mul,cost_one h]

theorem Rule.all {L : ClassFun ℝ n} {F : Vec d → Vec d → ℝ} (h : Rule L F)
    (x y : Fin n → Fin d) :
    value L x y = if thin (hist fun i => (x i,y i)) then F (hist x) (hist y) else 0 := by
  by_cases he : Function.Injective (fun i => (x i,y i))
  · rw [if_pos ((thin_iff _).mpr he),h _ _ he]
  rw [if_neg (mt (thin_iff _).mp he)]
  exact sum_eq_zero fun t _ => by rw [repeated he,mul_zero]

theorem fiber_sum {I : Type} [Fintype I] [DecidableEq I] (v : I → ℕ)
    (h : thin v) (hn : ∑ i, v i = n) : eta n v 1 = groupOrder ℝ n := by
  have he (i : I) : ((v i).factorial : ℝ) = 1 := by
    have hv := h i
    rcases (show v i = 0 ∨ v i = 1 by omega) with e|e <;> simp [e]
  have ht := Color.factorial v hn
  rw [groupOrder_eq]
  simpa [he] using ht

theorem sum_by_hist {I : Type} [Fintype I] [DecidableEq I] (n : ℕ)
    (F : (I → ℕ) → ℝ) (hf : ∀ v, ¬thin v → F v = 0) :
    (∑ x : Fin n → I, F (hist x)) = groupOrder ℝ n * ∑ v ∈ masses n I, F v := by
  calc
    _ = ∑ x : Fin n → I, ∑ v ∈ masses n I, (if hist x = v then 1 else 0) * F v := by
      apply sum_congr rfl
      intro x _
      simp [ite_mul,hist_sum]
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [← sum_mul]
      by_cases h : thin v
      · have he := fiber_sum v h (mem_masses.mp hv)
        simp only [eta,Equiv.Perm.coe_one,Function.comp_id,and_true] at he
        rw [he]
      simp [hf v h]

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Color Finset Equiv Equiv.Perm Virtual
variable {n d : ℕ} {L : ClassFun ℝ n} {F : Vec d → Vec d → ℝ}

def action (L x : ClassFun ℝ n) : ClassFun ℝ n := fun g =>
  ∑ t, L t * x (t*g)
def twist (x : ClassFun ℝ n) : ClassFun ℝ n := fun g => eps g * x g

theorem switch {I J : Type} [Fintype I] [Fintype J] (f : I → I → J → J → ℝ) :
    (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ j, ∑ i, f i j x y := by
  rw [sum_comm]
  simp_rw [← Fintype.sum_prod_type']
  let e : (I × I × J × J) ≃ (J × J × I × I) :=
    ⟨fun z => (z.2.2.1,z.2.2.2,z.1,z.2.1),fun z => (z.2.2.1,z.2.2.2,z.1,z.2.1),
      fun _ => rfl,fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro p
  rfl

def gridValue (F : Vec d → Vec d → ℝ) (P Q : Vec d → Prop)
    [DecidablePred P] [DecidablePred Q] (M : Mat d) : ℝ :=
  if P (row M) ∧ Q (col M) ∧ thin M then F (row M) (col M) else 0

theorem Rule.pairing (h : Rule L F) (P Q : Vec d → Prop) [DecidablePred P] [DecidablePred Q] :
    pair (action L (etaWhere n P)) (twist (etaWhere n Q)) =
    ∑ M ∈ masses n (Fin d × Fin d), gridValue F P Q M := by
  let f := fun (g t : G n) (x y : Fin n → Fin d) =>
    if P (hist x) ∧ Q (hist y) ∧ x ∘ (t*g : G n) = x ∧ y ∘ g = y then L t * eps g else 0
  have he (g : G n) :
      action L (etaWhere n P) g * twist (etaWhere n Q) g =
      ∑ t, ∑ x, ∑ y, f g t x y := by
    rw [action,twist,sum_mul]
    apply sum_congr rfl
    intro t _
    simp only [etaWhere]
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [f,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,← ite_and,
      and_assoc,and_left_comm,and_comm]
  have hv (x y : Fin n → Fin d) :
      (∑ t, ∑ g, f g t x y) =
      gridValue F P Q (hist (fun i => (x i,y i))) := by
    rw [gridValue,hist_row,hist_col]
    by_cases hp : P (hist x)
    · by_cases hq : Q (hist y)
      · simp only [hp,hq,true_and,← h.all,f]
        simp only [value,cost,mul_sum,mul_ite,mul_zero]
      simp [f,hq]
    simp [f,hp]
  unfold pair
  simp_rw [he]
  rw [switch f]
  simp_rw [hv]
  rw [← Fintype.sum_prod_type']
  change (groupOrder ℝ n)⁻¹ * (∑ p, gridValue F P Q (hist (joint n (Fin d) (Fin d) p))) = _
  rw [Equiv.sum_comp (joint n (Fin d) (Fin d)) (fun w => gridValue F P Q (hist w)),
    sum_by_hist n _ (fun v hv => by simp [gridValue,hv]),inv_mul_cancel_left₀ order_ne]

theorem twist_chi (n : ℕ) (b : Vec d) :
    twist (chi n b) = ∑ τ : G d, eps τ • twist (etaWhere n (target b τ)) := by
  funext g
  rw [twist,chi_apply,mul_sum,sum_apply]
  exact sum_congr rfl (fun _ _ => by rw [Pi.smul_apply,smul_eq_mul,twist]; ring)

theorem action_chi (L : ClassFun ℝ n) (a : Vec d) :
    action L (chi n a) = ∑ σ : G d, eps σ • action L (etaWhere n (target a σ)) := by
  funext g
  simp only [action,chi_apply,mul_sum,sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Rule.full (h : Rule L F) (a b : Vec d) :
    pair (action L (chi n a)) (twist (chi n b)) =
    ∑ σ : G d, eps σ * ∑ τ : G d, eps τ *
      ∑ M ∈ masses n (Fin d × Fin d), gridValue F (target a σ) (target b τ) M := by
  rw [action_chi,twist_chi,pair_left]
  apply sum_congr rfl
  intro σ _
  rw [Virtual.comm,pair_left]
  congr 1
  apply sum_congr rfl
  intro τ _
  rw [Virtual.comm,h.pairing]

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Finset Equiv Equiv.Perm Color
variable {d : ℕ} {a v : Vec d} {M : Mat d} {σ τ : G d}

def initial (r : ℕ) (a : Vec d) := ∑ i, if i.val < r then a i else 0

theorem initial_le (h : target a σ v) (r : ℕ) : initial r a ≤ initial r v := by
  have he : ∑ i : Fin d, min i.val r = ∑ i, min (σ i).val r :=
    (Equiv.sum_comp σ (fun i => min i.val r)).symm
  have goal : (initial r a + ∑ i, min (σ i).val r) ≤
      initial r v + ∑ i : Fin d, min i.val r := by
    unfold initial
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hv := h i
    split <;> omega
  omega

def mark (r c : ℕ) (M : Mat d) (p : Fin d × Fin d) :=
  (if p.1.val < r then M p else 0) + (if p.2.val < c then M p else 0)

theorem mark_sum (r c : ℕ) (M : Mat d) :
    ∑ p, mark r c M p = initial r (row M) + initial c (col M) := by
  simp only [mark,sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val < r <;> simp [h,row]
  · rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases h : j.val < c <;> simp [h,col]

def diagram (a : Vec d) : Mat d := fun p => if p.2.val < a p.1 then 1 else 0

theorem diagram_thin (a : Vec d) : thin (diagram a) := by
  intro i
  unfold diagram
  split <;> omega

theorem mark_le (ha : Antitone a) (hm : thin M)
    (i : Fin d) {r : ℕ} (hr : i.val ≤ r) (hr' : r ≤ i.val+1) (p : Fin d × Fin d) :
    mark r (a i) M p + diagram a p ≤ mark r (a i) (diagram a) p + M p := by
  have hh := hm p
  have hlo : p.1.val < r → a i ≤ a p.1 :=
    fun hu => ha (show p.1 ≤ i by omega)
  have hhi : r ≤ p.1.val → a p.1 ≤ a i :=
    fun hu => ha (show i ≤ p.1 by omega)
  unfold mark diagram
  split_ifs <;> omega

theorem mark_eq (ha : Antitone a) (hm : thin M)
    (hx : target (row (diagram a)) σ (row M)) (hy : target (col (diagram a)) τ (col M))
    (i : Fin d) {r : ℕ} (hr : i.val ≤ r) (hr' : r ≤ i.val+1) (p : Fin d × Fin d) :
    mark r (a i) M p + diagram a p = mark r (a i) (diagram a) p + M p := by
  have h (p : Fin d × Fin d) (_hp : p ∈ univ) := mark_le ha hm i hr hr' p
  refine (sum_eq_sum_iff_of_le h).mp ?_ p (mem_univ _)
  apply le_antisymm (sum_le_sum h)
  rw [sum_add_distrib,sum_add_distrib,mark_sum,mark_sum,← sum_row M,
    target_sum hx,sum_row]
  exact Nat.add_le_add_right (Nat.add_le_add (initial_le hx _) (initial_le hy _)) _

theorem force_matrix (ha : Antitone a) (hm : thin M)
    (hx : target (row (diagram a)) σ (row M)) (hy : target (col (diagram a)) τ (col M)) :
    M = diagram a := by
  funext p
  obtain ⟨i,j⟩ := p
  by_cases hc : j.val < a i
  · have hh := mark_eq ha hm hx hy i (r:=i.val+1) (by omega) le_rfl (i,j)
    simp only [mark,if_pos hc,if_pos (show i.val < i.val+1 by omega)] at hh
    omega
  · have hh := mark_eq ha hm hx hy i le_rfl (by omega) (i,j)
    simp only [mark,if_neg hc,if_neg (lt_irrefl i.val)] at hh
    omega

theorem fixed_target (h : target v σ v) : σ = 1 := by
  apply Equiv.ext
  intro i
  exact Fin.ext (Nat.add_left_cancel (h i)).symm

theorem force_all (ha : Antitone a) (hm : thin M)
    (hx : target (row (diagram a)) σ (row M)) (hy : target (col (diagram a)) τ (col M)) :
    M = diagram a ∧ σ = 1 ∧ τ = 1 := by
  have he := force_matrix ha hm hx hy
  subst M
  exact ⟨rfl,fixed_target hx,fixed_target hy⟩

end Reversals.Alt
end

noncomputable section
namespace Reversals.Alt
open Young Color Virtual ShapesData.Shapes Finset Equiv Equiv.Perm
variable {n d : ℕ} {a : Vec d} {L : ClassFun ℝ n} {F : Vec d → Vec d → ℝ}

theorem count_initial {m : ℕ} (h : m ≤ d) :
    ∑ i : Fin d, (if i.val < m then 1 else 0 : ℕ) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then 1 else 0)]
  have he : (range d).filter (fun j => j < m) = range m := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [sum_boole,he,card_range,Nat.cast_id]

theorem row_vector (x : CycleType n) : row (diagram (vector x)) = vector x := by
  funext i
  exact count_initial (le_trans (entry_bound (valid x) i.val) (Nat.le_succ n))

theorem col_vector (x : CycleType n) : col (diagram (vector x)) = vector (transpose x) := by
  funext j
  simp only [col,diagram,vector,rows_transpose,trans_entry (valid x),member_iff (valid x)]
  apply count_initial
  exact (List.length_filter_le _ _).trans ((shape_height (valid x)).2.trans (Nat.le_succ n))

theorem sole (ha : Antitone a) (σ τ : G d) (M : Mat d) (F : Vec d → Vec d → ℝ) :
    gridValue F (target (row (diagram a)) σ) (target (col (diagram a)) τ) M =
    if σ = 1 ∧ τ = 1 ∧ M = diagram a then F (row (diagram a)) (col (diagram a)) else 0 := by
  unfold gridValue
  split
  next hh =>
    obtain ⟨rfl,rfl,rfl⟩ := force_all ha hh.2.2 hh.1 hh.2.1
    simp
  next hn =>
    symm
    apply if_neg
    rintro ⟨rfl,rfl,rfl⟩
    exact hn ⟨(target_one _ _).mpr rfl,(target_one _ _).mpr rfl,diagram_thin _⟩

theorem Rule.diagram_pair (h : Rule L F) (ha : Antitone a)
    (hn : ∑ p, diagram a p = n) :
    pair (action L (chi n (row (diagram a)))) (twist (chi n (col (diagram a)))) =
    F (row (diagram a)) (col (diagram a)) := by
  rw [h.full]
  simp_rw [sole ha]
  simp only [ite_and,sum_ite_irrel,sum_const_zero]
  simp [mul_ite,hn]

theorem Rule.partition_pair {F : Vec (n+1) → Vec (n+1) → ℝ} (h : Rule L F)
    (x : CycleType n) :
    pair (action L (irrep x)) (twist (irrep (transpose x))) =
    F (vector x) (vector (transpose x)) := by
  have he := h.diagram_pair (vector_anti x) (by rw [← sum_row,row_vector,vector_sum])
  rw [row_vector,col_vector] at he
  exact he

theorem action_one (y : ClassFun ℝ n) : action (identity n) y = y := by
  funext g
  simp [action,identity,ite_mul]

theorem signed_partition (x : CycleType n) :
    pair (irrep x) (twist (irrep (transpose x))) = 1 := by
  have h := (rule_id n (n+1)).partition_pair x
  rwa [action_one] at h

theorem pair_twist (x : ClassFun ℝ n) : pair (twist x) (twist x) = pair x x := by
  unfold pair
  congr 1
  apply sum_congr rfl
  intro g _
  rcases eps_cases g with h|h <;> simp [twist,h]

theorem pair_eq (x y : ClassFun ℝ n) (hx : pair x x = 1) (hy : pair y y = 1)
    (h : pair x y = 1) : x = y := by
  have he : pair (x-y) (x-y) = 0 := by
    rw [sub_left,sub_right,sub_right,hx,hy,h,Virtual.comm y x,h]
    ring
  rw [pair,mul_eq_zero] at he
  have ht := he.resolve_left (inv_ne_zero (order_ne (K:=ℝ) (n:=n)))
  funext g
  have hu := (sum_eq_zero_iff_of_nonneg
    (fun z _ => mul_self_nonneg ((x-y) z))).mp ht g (mem_univ _)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hu)

theorem twist_char (x : CycleType n) : irrep (transpose x) = twist (irrep x) := by
  apply pair_eq
  · simp [ortho_partition]
  · simp [pair_twist,ortho_partition]
  · simpa using signed_partition (transpose x)

theorem twist_eq (x : CycleType n) (g : G n) : irrep (transpose x) g =
    (if sign g = 1 then (1:ℝ) else -1) * irrep x g := by
  rw [twist_char,twist]
  rcases Int.units_eq_one_or (sign g) with h|h <;> simp [eps,h]

end Reversals.Alt
end
