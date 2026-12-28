import Reversals.Base.Characters
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Cycle colourings and two-row characters -/

set_option autoImplicit false

noncomputable section
namespace Reversals.Cycles
open Finset Equiv Equiv.Perm
variable {n : ℕ} (g : G n)

abbrev Slots := (↥g.cycleFactorsFinset) ⊕ {i : Fin n // g i = i}

def len : Slots g → ℕ
  | Sum.inl c => c.val.support.card
  | Sum.inr _ => 1

def atPoint (i : Fin n) : Slots g :=
  if h : g i = i then Sum.inr ⟨i,h⟩
  else Sum.inl ⟨g.cycleOf i,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

theorem fixed_card :
    Fintype.card {i : Fin n // g i = i} = n - g.support.card := by
  have h := Fintype.card_subtype_compl (fun i => g i ≠ i)
  simp only [not_not,Fintype.card_fin,Fintype.card_subtype] at h
  rw [Fintype.card_subtype]
  exact h

theorem count (j : ℕ) : Fintype.card {c : Slots g // len g c = j} = m (shape g) j := by
  change _ = (g.partition.parts.count j)
  rw [parts_partition,Multiset.count_add,CycleType.count_def,Multiset.count_replicate]
  rw [Fintype.card_subtype,← show (∑ c : Slots g, if len g c = j then (1:ℕ) else 0) = #{c | len g c = j} by rw [sum_boole,Nat.cast_id],Fintype.sum_sum_type]
  congr 1
  · rw [sum_boole,Nat.cast_id,Fintype.card_subtype]
    rfl
  · by_cases he : 1 = j
    · subst j; simp [len,fixed_card]
    · simp [len,he]

theorem len_pos (c : Slots g) : 0 < len g c := by
  cases c with
  | inl c => exact card_pos.mpr (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
  | inr => exact Nat.one_pos

theorem at_fixed (j : {i : Fin n // g i = i}) (i : Fin n) :
    atPoint g i = Sum.inr j ↔ i = j.val := by
  rw [atPoint]
  split
  next => simp [Subtype.ext_iff]
  next h =>
    have hi : i ≠ j.val := by rintro rfl; exact h j.property
    simp [hi]

theorem at_moving (c : ↥g.cycleFactorsFinset) (i : Fin n) :
    atPoint g i = Sum.inl c ↔ i ∈ c.val.support := by
  rw [atPoint]
  split
  next h =>
    simp only [Sum.inr_ne_inl,false_iff]
    intro he
    exact (mem_support.mp he) (((mem_cycleFactorsFinset_iff.mp c.property).2 i he).trans h)
  next h =>
    rw [Sum.inl.injEq,Subtype.ext_iff]
    exact (eq_comm.trans (g.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.property i))

theorem fiber (c : Slots g) : #{i | atPoint g i = c} = len g c := by
  cases c with
  | inl c =>
    have he : univ.filter (fun i => atPoint g i = Sum.inl c) = c.val.support := by
      ext i; simp only [mem_filter,mem_univ,true_and,at_moving]
    rw [he]; rfl
  | inr j =>
    have he : univ.filter (fun i => atPoint g i = Sum.inr j) = {j.val} := by
      ext i; simp only [mem_filter,mem_univ,true_and,at_fixed,mem_singleton]
    rw [he,card_singleton]; rfl

theorem onto : Function.Surjective (atPoint g) := by
  intro c
  obtain ⟨i,hi⟩ := card_pos.mp ((len_pos g c).trans_eq (fiber g c).symm)
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem stays (i : Fin n) : atPoint g (g i) = atPoint g i := by
  by_cases hi : g i = i
  · rw [hi]
  have hj : g (g i) ≠ g i := fun he => hi (g.injective he)
  simp only [atPoint,dif_neg hi,dif_neg hj,Sum.inl.injEq,Subtype.ext_iff,cycleOf_self_apply]

theorem same {i j : Fin n} (he : atPoint g i = atPoint g j) : g.SameCycle i j := by
  by_cases hi : g i = i
  · have he' : atPoint g j = Sum.inr ⟨i,hi⟩ := by rw [← he,atPoint,dif_pos hi]
    have h := (at_fixed g _ j).mp he'
    change j = i at h
    subst j; exact SameCycle.rfl
  have hm : j ∈ (g.cycleOf i).support := by
    apply (at_moving g ⟨g.cycleOf i,cycleOf_mem_cycleFactorsFinset_iff.mpr
      (mem_support.mpr hi)⟩ j).mp
    rw [← he,atPoint,dif_neg hi]
  exact (mem_support_cycleOf_iff.mp hm).1

end Reversals.Cycles
end

namespace Reversals.Detect
open Finset
variable {n i : ℕ} {x y : CycleType n}

structure First (x y : CycleType n) (i : ℕ) : Prop where
  diff : m x i ≠ m y i
  agree : ∀ j, j < i → m x j = m y j

theorem First.positive (h : First x y i) : 1 ≤ i := by
  by_contra! hs
  have h0 : i = 0 := by omega
  exact h.diff (by simp [h0])

theorem First.tail (h : First x y i) : moment x i 1 = moment y i 1 := by
  have hm (j : ℕ) (hj : 1 ≤ j) (he : j ≤ i) : moment x j 1 = moment y j 1 := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h0 : j = 0
      · rw [h0,total_one,total_one]
      have hz := ih (by omega) (by omega)
      rw [moment_step x j 1,moment_step y j 1,h.agree j he] at hz
      exact Nat.add_left_cancel hz
  exact hm i h.positive le_rfl

theorem tail_le (x : CycleType n) (i : ℕ) : moment x i 1 ≤ n := by
  induction i with
  | zero => rw [moment_step]; simp [total_one]
  | succ i ih => rw [moment_step] at ih; omega

theorem tail_gap (x : CycleType n) (i : ℕ) :
    moment x i 1 = 0 ∨ i ≤ moment x i 1 := by
  rcases (lengths x i).eq_empty_or_nonempty with hz|⟨d,hd⟩
  · left; simp [moment,hz]
  right
  obtain ⟨hp,hq⟩ := (mem_lengths x).mp hd
  have hb : i ≤ d^1 * m x d := by rw [pow_one]; exact le_trans hq (Nat.le_mul_of_pos_right d hp)
  exact hb.trans (single_le_sum (f:=fun k => k^1 * m x k)
    (fun _ _ => Nat.zero_le _) hd)

theorem past_half (x : CycleType n) (hi : n < 2*i) :
    m x i = if moment x i 1 = i then 1 else 0 := by
  have h1 := tail_le x i
  have h2 := moment_step x i 1
  rw [pow_one] at h2
  have h3 := tail_gap x (i+1)
  by_cases hz : m x i = 0
  · rw [hz,mul_zero] at h2
    rw [if_neg (by omega),hz]
  have hm := Nat.le_mul_of_pos_right i (show 0 < m x i by omega)
  have he : m x i = 1 := by
    by_contra! hn
    have hb := Nat.mul_le_mul_left i (show 2 ≤ m x i by omega)
    omega
  rw [he,mul_one] at h2
  rw [if_pos (by omega),he]

theorem First.half (h : First x y i) : 2*i ≤ n := by
  by_contra! hn
  apply h.diff
  rw [past_half x hn,past_half y hn,h.tail]

end Reversals.Detect

noncomputable section
namespace Reversals.Cycles
open Color Finset Equiv Equiv.Perm
variable {n : ℕ} {I : Type} (g : G n)

theorem const_on {w : Fin n → I} (hw : w ∘ g = w) {i j : Fin n}
    (he : atPoint g i = atPoint g j) : w i = w j := by
  obtain ⟨k,hk,rfl⟩ := (same g he).exists_pow_eq'
  clear hk he
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply]
    exact ih.trans (congrFun hw _).symm

theorem slot_injective :
    Function.Injective (fun u : Slots g → I => u ∘ atPoint g) := by
  intro f h he
  funext c
  obtain ⟨i,rfl⟩ := onto g c
  exact congrFun he i

theorem slot_fixed (u : Slots g → I) : (u ∘ atPoint g) ∘ g = u ∘ atPoint g := by
  funext i
  simp [stays]

theorem slot_surj {w : Fin n → I} (hw : w ∘ g = w) :
    ∃ u : Slots g → I, u ∘ atPoint g = w := by
  choose f hf using onto g
  exact ⟨w ∘ f,funext fun i => const_on g hw (hf (atPoint g i))⟩

variable [DecidableEq I]

def weights (u : Slots g → I) (k : I) : ℕ :=
  ∑ c, if u c = k then len g c else 0

theorem hist_weights (u : Slots g → I) : hist (u ∘ atPoint g) = weights g u := by
  funext i
  unfold hist weights
  rw [← sum_fiberwise univ (atPoint g)]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ _j ∈ univ.filter (fun j => atPoint g j = c), (if u c = i then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro j hj
      simp only [Function.comp_apply,(mem_filter.mp hj).2]
    _ = _ := by by_cases h : u c = i <;> simp [h,fiber]

variable [Fintype I]

theorem weights_sum (u : Slots g → I) : ∑ k, weights g u k = n := by
  rw [← hist_weights,hist_sum]

theorem eta_slot (P : (I → ℕ) → Prop) [DecidablePred P] :
    etaWhere n P g = ∑ u : Slots g → I, if P (weights g u) then 1 else 0 := by
  rw [etaWhere,sum_boole,sum_boole]
  congr 1
  symm
  apply card_bij (fun u _ => u ∘ atPoint g)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,by rw [hist_weights]; exact (mem_filter.mp hu).2,slot_fixed g u⟩
  · exact fun _ _ _ _ h => slot_injective g h
  · intro w hw
    obtain ⟨hv,hf⟩ := (mem_filter.mp hw).2
    obtain ⟨u,rfl⟩ := slot_surj g hf
    rw [hist_weights] at hv
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

end Reversals.Cycles
end

noncomputable section
namespace Reversals.Cycles
open Finset Equiv Detect
variable {n d i : ℕ} {g h : G n}

abbrev Short (g : G n) (i : ℕ) := {c : Slots g // len g c < i}

theorem small_card (g : G n) (i j : ℕ) :
    Fintype.card {c : Short g i // len g c.val = j} =
      if j < i then m (shape g) j else 0 := by
  by_cases he : j < i
  · rw [if_pos he,← count]
    apply Fintype.card_congr
    exact ⟨fun c => ⟨c.val.val,c.property⟩,
      fun c => ⟨⟨c.val,c.property.trans_lt he⟩,c.property⟩,fun _ => rfl,fun _ => rfl⟩
  · rw [if_neg he]
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun c => he (c.property.symm.trans_lt c.val.property)⟩

theorem match_short (hi : First (shape g) (shape h) i) :
    ∃ e : Short g i ≃ Short h i, ∀ c, len h (e c).val = len g c.val := by
  let e (j : ℕ) := Fintype.equivOfCardEq
    (α:={c : Short g i // len g c.val = j}) (β:={c : Short h i // len h c.val = j})
    (by rw [small_card,small_card]; split; exact hi.agree j (by assumption); rfl)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

abbrev Paint (g : G n) (d : ℕ) := Slots g → Fin (d+1)

def light (i : ℕ) (u : Paint g d) := ∀ c, u c ≠ 0 → len g c < i

instance (i : ℕ) (u : Paint g d) : Decidable (light i u) := by unfold light; infer_instance

def extend (u : Short g i → Fin (d+1)) : Paint g d := fun c =>
  if h : len g c < i then u ⟨c,h⟩ else 0

theorem light_extend (u : Short g i → Fin (d+1)) : light i (extend u) := by
  intro c hc
  by_contra he
  exact hc (dif_neg he)

theorem extend_injective : Function.Injective (extend (g:=g) (i:=i) (d:=d)) := by
  intro u v he
  funext c
  have hh := congrFun he c.val
  simpa [extend,c.property] using hh

theorem light_onto {u : Paint g d} (hu : light i u) :
    ∃ v : Short g i → Fin (d+1), extend v = u := by
  refine ⟨fun c => u c.val,?_⟩
  funext c
  rw [extend]
  split
  next => rfl
  next he => exact (not_ne_iff.mp (mt (hu c) he)).symm

theorem nonzero_weight (u : Short g i → Fin (d+1)) {k : Fin (d+1)} (hk : k ≠ 0) :
    weights g (extend u) k = ∑ c : Short g i, if u c = k then len g c.val else 0 := by
  rw [weights,← sum_subset (filter_subset (fun c => len g c < i) univ) (by
    intro c hc hn
    have he := (not_and.mp (mt mem_filter.mpr hn)) hc
    simp [extend,he,hk.symm])]
  rw [sum_subtype (univ.filter (fun c => len g c < i)) (p:=fun c => len g c < i)
    (fun _ => by simp)]
  apply sum_congr rfl
  intro c _
  simp only [extend,dif_pos c.property]

theorem equal_weights {u : Paint g d} {v : Paint h d}
    (he : ∀ k, k ≠ 0 → weights g u k = weights h v k) :
    weights g u = weights h v := by
  funext k
  by_cases hk : k = 0
  · subst k
    have e := (weights_sum g u).trans (weights_sum h v).symm
    have hh : ∑ k ∈ univ.erase 0, weights g u k = ∑ k ∈ univ.erase 0, weights h v k :=
      sum_congr rfl (fun k hk => he k (mem_erase.mp hk).1)
    rw [← sum_erase_add univ _ (mem_univ 0),← sum_erase_add univ (weights h v) (mem_univ 0),
      hh] at e
    exact Nat.add_left_cancel e
  exact he k hk

def lightCount (g : G n) (i : ℕ) (P : (Fin (d+1) → ℕ) → Prop) [DecidablePred P] : ℝ :=
  ∑ u : Paint g d, if P (weights g u) ∧ light i u then 1 else 0

theorem light_sum (g : G n) (i : ℕ) (P : (Fin (d+1) → ℕ) → Prop) [DecidablePred P] :
    lightCount g i P =
      ∑ u : Short g i → Fin (d+1), if P (weights g (extend u)) then 1 else 0 := by
  rw [lightCount,sum_boole,sum_boole]
  congr 1
  symm
  apply card_bij (fun u _ => extend u)
  · exact fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2,light_extend u⟩
  · exact fun _ _ _ _ he => extend_injective he
  · intro u hu
    obtain ⟨hp,hl⟩ := (mem_filter.mp hu).2
    obtain ⟨v,rfl⟩ := light_onto hl
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

theorem light_eq (hi : First (shape g) (shape h) i) (P : (Fin (d+1) → ℕ) → Prop)
    [DecidablePred P] : lightCount g i P = lightCount h i P := by
  obtain ⟨e,he⟩ := match_short hi
  rw [light_sum,light_sum]
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _))
  intro u
  have hw : weights g (extend u) =
      weights h (extend ((Equiv.arrowCongr e (Equiv.refl _)) u)) := by
    apply equal_weights
    intro k hk
    rw [nonzero_weight _ hk,nonzero_weight _ hk]
    apply Fintype.sum_equiv e
    intro c
    simp [he]
  rw [hw]

end Reversals.Cycles
end

noncomputable section
namespace Reversals.Cycles
open Finset Equiv Detect Alt Young Color
variable {n d i : ℕ} {g : G n} {a : Vec (d+1)} {σ : G (d+1)}

def residual (u : Paint g d) :=
  ∑ c, if u c ≠ 0 then len g c else 0

theorem mass (u : Paint g d) : weights g u 0 + residual u = n := by
  have total : ∑ c, len g c = n := by
    have h := weights_sum g u
    simp only [weights] at h
    rwa [sum_comm,show (∑ c, ∑ k : Fin (d+1), if u c = k then len g c else 0) =
        ∑ c, len g c by simp] at h
  rw [weights,residual,← sum_add_distrib]
  refine Eq.trans ?_ total
  exact sum_congr rfl (fun c _ => by by_cases he : u c = 0 <;> simp [he])

theorem budget {u : Paint g d} (hu : target a σ (weights g u)) (ha : n ≤ a 0 + i) :
    residual u + (σ 0).val ≤ i := by
  have he := hu 0
  rw [Fin.val_zero] at he
  have hm := mass u
  omega

theorem length_bound {u : Paint g d} {c : Slots g} (hc : u c ≠ 0) :
    len g c ≤ residual u := by
  unfold residual
  exact le_trans (le_of_eq (if_pos hc).symm) (single_le_sum
    (f:=fun z => if u z ≠ 0 then len g z else 0) (fun _ _ => Nat.zero_le _) (mem_univ c))

def solo (c : Slots g) (q : Fin (d+1)) : Paint g d := fun z => if z = c then q else 0

theorem solo_injective {q : Fin (d+1)} (hq : q ≠ 0) :
    Function.Injective (fun c : Slots g => solo c q) := by
  intro c t he
  by_contra hn
  have hu := congrFun he c
  simp [solo,hn,hq] at hu

theorem only_long {u : Paint g d} (hu : target a σ (weights g u)) (ha : n = a 0 + i)
    (hn : ¬light i u) :
    ∃ c : Slots g, len g c = i ∧ u c ≠ 0 ∧ u = solo c (u c) ∧ σ 0 = 0 := by
  unfold light at hn
  push_neg at hn
  obtain ⟨c,hc,hl⟩ := hn
  have he := budget hu ha.le
  have hm := length_bound hc
  have h0 : σ 0 = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
  refine ⟨c,by omega,hc,?_,h0⟩
  funext z
  by_cases hz : z = c
  · simp [solo,hz]
  rw [solo,if_neg hz]
  by_contra hne
  let f (t : Slots g) := if u t ≠ 0 then len g t else 0
  have h1 : f z ≤ ∑ t ∈ univ.erase c, f t :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hz,mem_univ _⟩)
  have h2 : ∑ t ∈ univ.erase c, f t + f c = residual u :=
    sum_erase_add univ f (mem_univ c)
  rw [show f c = len g c from if_pos hc] at h2
  rw [show f z = len g z from if_pos hne] at h1
  have := len_pos g z
  omega

theorem solo_weight (c : Slots g) (q : Fin (d+1)) {k : Fin (d+1)} (hk : k ≠ 0) :
    weights g (solo c q) k = if q = k then len g c else 0 := by
  rw [weights,sum_eq_single_of_mem c (mem_univ _)]
  · simp [solo]
  · intro t _ ht
    simp [solo,ht,hk.symm]

theorem color_one {u : Paint g d} (hu : target a σ (weights g u)) (ha : n = a 0 + i)
    (hn : ¬ light i u) {q : Fin (d+1)} (hq : q.val = 1) (hp : 0 < a q) :
    ∃ c : Slots g, len g c = i ∧ u = solo c q := by
  obtain ⟨c,hl,hc,hs,h0⟩ := only_long hu ha hn
  have hqn : q ≠ 0 := fun e => by rw [e,Fin.val_zero] at hq; omega
  have hσ : 0 < (σ q).val := by
    by_contra! hz
    exact hqn (σ.injective ((Fin.ext (show (σ q).val = (0:Fin (d+1)).val by
      rw [Fin.val_zero]; omega)).trans h0.symm))
  have he := hu q
  have hw : u c = q := by
    by_contra hnq
    rw [hs,solo_weight c _ hqn,if_neg hnq] at he
    omega
  exact ⟨c,hl,hs.trans (congrArg (solo c) hw)⟩

end Reversals.Cycles
end

noncomputable section
namespace Reversals.Cycles
open Color Finset Alt Detect Equiv Equiv.Perm
variable {n d i : ℕ} {g h : G n} {a : Vec (d+1)} {σ : G (d+1)}

def spike (n i : ℕ) (q : Fin (d+1)) : Vec (d+1) :=
  fun k => if k = 0 then n-i else if q = k then i else 0

theorem solo_not_light {q : Fin (d+1)} (hq : q ≠ 0) {c : Slots g} (hc : len g c = i) :
    ¬ light i (solo c q) := by
  intro he
  have hh := he c (by simpa [solo])
  omega

theorem solo_weights {q : Fin (d+1)} (hq : q ≠ 0) {c : Slots g} (hc : len g c = i) :
    weights g (solo c q) = spike n i q := by
  funext k
  rw [spike]
  by_cases he : k = 0
  · subst k
    rw [if_pos rfl]
    have hr : residual (solo c q) = i := by
      rw [residual,sum_eq_single_of_mem c (mem_univ c)]
      · simp [solo,hq,hc]
      · intro t _ ht
        simp [solo,ht]
    have hw := mass (solo c q)
    rw [hr] at hw
    omega
  rw [if_neg he,solo_weight c q he,hc]

def heavyCount (g : G n) (i : ℕ) (P : Vec (d+1) → Prop) [DecidablePred P] : ℝ :=
  ∑ u : Paint g d, if P (weights g u) ∧ ¬ light i u then 1 else 0

theorem split_count (g : G n) (i : ℕ) (P : Vec (d+1) → Prop) [DecidablePred P] :
    etaWhere n P g = lightCount g i P + heavyCount g i P := by
  rw [eta_slot,lightCount,heavyCount,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases he : light i u <;> simp [he]

theorem heavy_exact (ha : n = a 0 + i)
    {q : Fin (d+1)} (hq : q.val = 1) (hp : 0 < a q) (σ : G (d+1)) :
    heavyCount g i (target a σ) =
      if target a σ (spike n i q) then (m (shape g) i:ℝ) else 0 := by
  have hq0 : q ≠ 0 := by intro he; rw [he,Fin.val_zero] at hq; omega
  by_cases he : target a σ (spike n i q)
  · rw [if_pos he,heavyCount,sum_boole,← count,Fintype.card_subtype]
    congr 1
    symm
    apply card_bij (fun c _ => solo c q)
    · intro c hc
      have hl := (mem_filter.mp hc).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [solo_weights hq0 hl]; exact he,
        solo_not_light hq0 hl⟩
    · exact fun _ _ _ _ hh => solo_injective hq0 hh
    · intro u hu
      obtain ⟨ht,hn⟩ := (mem_filter.mp hu).2
      obtain ⟨c,hc,hu⟩ := color_one ht ha hn hq hp
      exact ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩,hu.symm⟩
  rw [if_neg he]
  apply sum_eq_zero
  intro u _
  split
  next ht =>
    obtain ⟨c,hc,hu⟩ := color_one ht.1 ha ht.2 hq hp
    have hw := ht.1
    rw [hu,solo_weights hq0 hc] at hw
    exact (he hw).elim
  next => rfl

theorem coefficient (hi : First (shape g) (shape h) i) (ha : n = a 0 + i)
    {q : Fin (d+1)} (hq : q.val = 1) (hp : 0 < a q) {π : G (d+1)}
    (perm : ∀ σ, target a σ (spike n i q) ↔ σ = π) :
    chi n a g - chi n a h = eps π * ((m (shape g) i:ℝ) - m (shape h) i) := by
  rw [chi_apply,chi_apply,← sum_sub_distrib]
  simp_rw [← mul_sub,split_count g i,split_count h i,light_eq hi,add_sub_add_left_eq_sub,
    heavy_exact ha hq hp]
  simp only [perm]
  rw [sum_eq_single_of_mem π (mem_univ _)]
  · simp
  intro σ _ he
  simp [he]

end Reversals.Cycles
end

noncomputable section
namespace Reversals.Cycles
open Color Alt Young Detect ShapesData.Shapes Equiv Equiv.Perm
variable {n i : ℕ} {g h : G n} {x : CycleType n} {q p : Fin (n+1)}

theorem target_unique {v a : Vec (n+1)} {π : G (n+1)} (hp : target a π v) (σ : G (n+1)) :
    target a σ v ↔ σ = π := by
  constructor
  · intro he
    apply Equiv.ext
    intro j
    exact Fin.ext (Nat.add_left_cancel ((he j).symm.trans (hp j)))
  · rintro rfl; exact hp

theorem first_match (hx : rows x = first n i) (hq : q.val = 1) :
    vector x = spike n i q := by
  funext j
  by_cases he : j = 0
  · simp [vector,hx,first,spike,he]
  by_cases hm : q = j
  · rw [← hm,vector,hq,hx,spike,if_neg (show q ≠ 0 by
      intro hh;rw [hh,Fin.val_zero] at hq;omega),if_pos rfl]
    rfl
  rw [spike,if_neg he,if_neg hm,vector,hx]
  apply entry_out
  simp only [first,List.length_cons,List.length_nil]
  have h0 : j.val ≠ 0 := fun h => he (Fin.ext h)
  have h1 : q.val ≠ j.val := fun h => hm (Fin.ext h)
  omega

theorem first_sign (hi : First (shape g) (shape h) i) (hx : rows x = first n i) :
    irrep x g - irrep x h = (m (shape g) i:ℝ) - m (shape h) i := by
  have h0 := hi.positive
  have hw := hi.half
  let q : Fin (n+1) := ⟨1,by omega⟩
  have hq : q.val = 1 := rfl
  have he : n = vector x 0 + i := by simp [vector,hx,first]; omega
  have hp : 0 < vector x q := by rw [vector,hq,hx]; exact h0
  have ht := (target_one (vector x) _).mpr (first_match hx hq).symm
  simpa [irrep] using coefficient hi he hq hp (target_unique ht)

end Reversals.Cycles
end

noncomputable section
namespace Reversals.Cycles
open Finset Equiv Alt Color
open scoped Classical
variable {n j : ℕ} {q : Fin (n+1)} {g : G n}

def subsets (g : G n) (j : ℕ) := #{s : Finset (Slots g) | ∑ z ∈ s, len g z = j}

def colourSubset (q : Fin (n+1)) (s : Finset (Slots g)) : Paint g n :=
  fun z => if z ∈ s then q else 0

theorem colour_weight (hq : q ≠ 0) (s : Finset (Slots g)) :
    weights g (colourSubset q s) q = ∑ z ∈ s, len g z := by
  rw [weights]
  simp only [colourSubset,ite_eq_left_iff,hq.symm,imp_false,not_not]
  rw [← sum_filter]
  congr 1
  ext c
  simp

theorem subset_spike (hq : q ≠ 0) (s : Finset (Slots g))
    (hs : ∑ z ∈ s, len g z = j) : weights g (colourSubset q s) = spike n j q := by
  funext i
  by_cases he : i = 0
  · subst i
    have hh : residual (colourSubset q s) = j := by
      rw [← hs,← colour_weight hq s]
      apply sum_congr rfl
      intro z _
      by_cases h : z ∈ s <;> simp [colourSubset,h,hq,hq.symm]
    rw [spike,if_pos rfl]
    have hm := mass (colourSubset q s)
    omega
  by_cases ha : q = i
  · subst i
    rw [colour_weight hq,hs,spike,if_neg hq,if_pos rfl]
  rw [spike,if_neg he,if_neg ha,weights]
  apply sum_eq_zero
  intro z _
  split_ifs with h
  · unfold colourSubset at h
    split at h <;> first | contradiction | exact (he h.symm).elim
  · rfl

theorem spike_subset (u : Paint g n) (hu : weights g u = spike n j q) :
    colourSubset q (univ.filter fun z => u z = q) = u := by
  funext z
  simp only [colourSubset,mem_filter,mem_univ,true_and]
  split
  next h => exact h.symm
  next h =>
    by_contra hn
    have he : len g z ≤ weights g u (u z) := by
      refine le_trans ?_ (single_le_sum (f:=fun c => if u c = u z then len g c else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ z))
      simp
    rw [hu,spike,if_neg (Ne.symm hn),if_neg (Ne.symm h)] at he
    exact not_lt_of_ge he (len_pos g z)

theorem spike_card (g : G n) (j : ℕ) (hq : q ≠ 0) :
    #{u : Paint g n | weights g u = spike n j q} = subsets g j := by
  symm
  apply card_bij (fun s _ => colourSubset q s)
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,subset_spike hq s (mem_filter.mp hs).2⟩
  · intro s _ t _ he
    ext x
    have ha := congrFun he x
    by_cases h : x ∈ s <;> by_cases k : x ∈ t <;> simp [colourSubset,h,k,hq,hq.symm] at ha ⊢
  · intro u hu
    have he := (mem_filter.mp hu).2
    have ht := spike_subset u he
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,?_⟩,ht⟩
    rw [← colour_weight hq,ht,he,spike,if_neg hq,if_pos rfl]

end Reversals.Cycles
end

noncomputable section
namespace Reversals.Cycles
open Finset Equiv Equiv.Perm Young ShapesData.Shapes Alt Color Detect
open scoped Classical
variable {n i j : ℕ} {q : Fin (n+1)} {g h : G n} {x : CycleType n}
variable {v : Vec (n+1)} {σ : G (n+1)}

theorem target_fixed (hx : rows x = first n j) (ht : target (vector x) σ v)
    {k : Fin (n+1)} (hk : 2 ≤ k.val) : σ k = k := by
  have h := ht k
  rw [vector,hx,entry_out (by simp [first];omega)] at h
  by_contra he
  have hu : k.val < (σ k).val := by
    have hne : (σ k).val ≠ k.val := fun e => he (Fin.ext e)
    omega
  exact he (σ.injective (target_fixed hx ht (k:=σ k) (by omega)))
termination_by n-k.val
decreasing_by omega

theorem two_choices (hx : rows x = first n j) (hq : q.val = 1)
    (ht : target (vector x) σ v) : σ = 1 ∨ σ = swap 0 q := by
  have hz := Fin.val_zero (n:=n+1)
  have he (k : Fin (n+1)) (hk : k = 0 ∨ k = q) : σ k = 0 ∨ σ k = q := by
    by_contra! hn
    have hl : 2 ≤ (σ k).val := by
      have ha : (σ k).val ≠ 0 := fun t => hn.1 (Fin.ext t)
      have hb : (σ k).val ≠ q.val := fun t => hn.2 (Fin.ext t)
      omega
    have := σ.injective (target_fixed hx ht hl)
    rcases hk with rfl|rfl <;> omega
  have hne : σ 0 ≠ σ q := σ.injective.ne (by omega)
  rcases he 0 (.inl rfl) with h₀|h₀
  · left
    have h₁ := (he q (.inr rfl)).resolve_left (by rw [h₀] at hne;exact hne.symm)
    apply Equiv.ext
    intro k
    rw [one_apply]
    by_cases h : k.val=0
    · rw [show k=0 from Fin.ext h,h₀]
    by_cases hm : k.val=q.val
    · rw [show k=q from Fin.ext hm,h₁]
    exact target_fixed hx ht (by omega)
  · right
    have h₁ := (he q (.inr rfl)).resolve_right (by rw [h₀] at hne;exact hne.symm)
    apply Equiv.ext
    intro k
    by_cases h : k.val=0
    · rw [show k=0 from Fin.ext h,h₀,swap_apply_left]
    by_cases hm : k.val=q.val
    · rw [show k=q from Fin.ext hm,h₁,swap_apply_right]
    rw [swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact target_fixed hx ht (by omega)

theorem swapped_match (hx : rows x = first n j) (hq : q.val=1) (hj : 1 ≤ j) (hn : j ≤ n) :
    target (vector x) (swap 0 q) (spike n (j-1) q) := by
  have hq₀ : q ≠ 0 := by intro e;rw [e,Fin.val_zero] at hq;omega
  intro k
  by_cases h : k=0
  · subst k;rw [spike,if_pos rfl,vector,hx,swap_apply_left,hq]
    change n-(j-1)+0=n-j+1
    omega
  by_cases hm : k=q
  · subst k;rw [spike,if_neg hq₀,if_pos rfl,vector,hx,swap_apply_right,hq]
    change j-1+1=j+0
    omega
  rw [spike,if_neg h,if_neg (Ne.symm hm),swap_apply_of_ne_of_ne h hm,vector,hx,
    entry_out (by
      have ht : k.val ≠ 0 := fun t => h (Fin.ext t)
      have hu : k.val ≠ q.val := fun t => hm (Fin.ext t)
      simp [first];omega)]

theorem eta_subsets (g : G n) (hq : q ≠ 0) (ht : target (vector x) σ (spike n j q)) :
    etaWhere n (target (vector x) σ) g = (subsets g j:ℝ) := by
  have he (v : Vec (n+1)) : target (vector x) σ v ↔ v = spike n j q := by
    refine ⟨fun h => funext fun k => Nat.add_right_cancel ((h k).trans (ht k).symm),?_⟩
    rintro rfl; exact ht
  rw [eta_slot,sum_boole,← spike_card g j hq]
  congr 2
  ext u
  simp only [mem_filter,he]

theorem two_row_char (g : G n) (hx : rows x = first n j) (hj : 1 ≤ j) (hn : j ≤ n) :
    irrep x g = (subsets g j:ℝ) - subsets g (j-1) := by
  let q : Fin (n+1) := ⟨1,by omega⟩
  have hq : q.val=1 := rfl
  have hq₀ : q ≠ 0 := by intro e;rw [e,Fin.val_zero] at hq;omega
  have hne : (1 : G (n+1)) ≠ swap 0 q := by
    intro e
    have h := congrArg (fun f : G (n+1) => f 0) e
    exact hq₀ (by simpa using h.symm)
  have ht := (target_one (vector x) _).mpr (first_match hx hq).symm
  rw [irrep,chi_apply,← sum_subset (s₁:={1,swap 0 q}) (subset_univ _)]
  · rw [sum_pair hne,eps_one,one_mul,eta_subsets g hq₀ ht,
      eta_subsets g hq₀ (swapped_match hx hq hj hn)]
    simp [eps,sign_swap hq₀.symm,sub_eq_add_neg]
  intro σ _ hs
  rw [eta_slot,sum_eq_zero,mul_zero]
  intro u _
  exact if_neg fun he => hs (by simpa using two_choices hx hq he)

end Reversals.Cycles
end
