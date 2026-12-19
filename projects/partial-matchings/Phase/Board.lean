import Phase.Finite

/-! Each actual fragment has a distinct name and two different addresses.
A direction specifies which address is its arrival. A free end carries its
terminal colour. The side of a socket is flipped only on departure. -/
namespace Bicolor.Phase.Incidence
open Directed Node
open Reading (Choice)
set_option maxHeartbeats 1500000

def opposite : Node → Node
  | rf => rg | rg => rf | bf => bg | bg => bf

@[simp] theorem flip_flip (v : Node) : opposite (opposite v)=v := by cases v <;> rfl

structure Board where
  ids : List Nat
  unique : ids.Nodup
  pin : Nat → Bool → Option Node
  red : Nat → Bool → Bool
  live : ∀ i∈ids,∀ b,pin i b=none → ∃ v,pin i (!b)=some v

namespace Board
variable (d : Board) (a : Choice)
def beginAt (i : Nat) : Option Job :=
  if (d.pin i (!a i)).isNone then (d.pin i (a i)).map (fun v => (i,v)) else none

def depart (i : Nat) : Option Edge :=
  (d.pin i (!a i)).map (fun v => ⟨i,opposite v,d.pin i (a i)⟩)

def arrive (i : Nat) : Option Job := (d.pin i (a i)).map (fun v => (i,v))
def send (i : Nat) : Option Job := (d.pin i (!a i)).map (fun v => (i,opposite v))
def q := d.ids.filterMap (d.beginAt a)
def l := d.ids.filterMap (d.depart a)
def ins := inputs (d.q a) (d.l a)
def outs := (d.l a).map Edge.here

private theorem good (s : List Nat) (p : ∀ i∈s,∀ b,d.pin i b=none → ∃ v,d.pin i (!b)=some v) :
    (names (s.filterMap (d.beginAt a)) (s.filterMap (d.depart a))).Perm s ∧
    (inputs (s.filterMap (d.beginAt a)) (s.filterMap (d.depart a))).Perm
      (s.filterMap (d.arrive a)) ∧
    (s.filterMap (d.depart a)).map Edge.here=s.filterMap (d.send a) := by
  induction s with
  | nil => exact ⟨.nil,.nil,rfl⟩
  | cons i s ih =>
    obtain ⟨r,t,w⟩ := ih (fun j h => p j (.tail _ h))
    unfold names at r ⊢
    unfold inputs at t ⊢
    cases x : d.pin i (!a i) with
    | none =>
      obtain ⟨v,u⟩ := p _ (.head _) _ x
      simp only [Bool.not_not] at u
      rw [List.filterMap_cons_some (show d.beginAt a i=some (i,v) by simp [beginAt,x,u]),
          List.filterMap_cons_none (show d.depart a i=none by simp [depart,x]),
          List.filterMap_cons_some (show d.arrive a i=some (i,v) by simp [arrive,u]),
          List.filterMap_cons_none (show d.send a i=none by simp [send,x])]
      exact ⟨.cons _ r,.cons _ t,w⟩
    | some v =>
      let e : Edge := ⟨i,opposite v,d.pin i (a i)⟩
      rw [List.filterMap_cons_none (show d.beginAt a i=none by simp [beginAt,x]),
          List.filterMap_cons_some (show d.depart a i=some e by simp [depart,x,e]),
          List.filterMap_cons_some (show d.send a i=some (i,opposite v) by simp [send,x])]
      refine ⟨List.perm_middle.trans (.cons _ r),?_,by rw [List.map_cons,w];rfl⟩
      have h : e.go=d.arrive a i := rfl
      cases y : d.arrive a i with
      | none => rw [List.filterMap_cons_none (h.trans y),List.filterMap_cons_none y];exact t
      | some u =>
        rw [List.filterMap_cons_some (h.trans y),List.filterMap_cons_some y]
        exact List.perm_middle.trans (.cons _ t)

theorem labels : (names (d.q a) (d.l a)).Perm d.ids := (d.good a _ d.live).1
theorem fresh_all : fresh (d.q a) (d.l a) := (d.labels a).symm.nodup d.unique
theorem in_perm : (d.ins a).Perm (d.ids.filterMap (d.arrive a)) := (d.good a _ d.live).2.1
theorem out_eq : d.outs a=d.ids.filterMap (d.send a) := (d.good a _ d.live).2.2

variable {a} {i : Nat} {v : Node}
theorem input : (i,v)∈d.ins a ↔ i∈d.ids ∧ d.pin i (a i)=some v := by
  rw [(d.in_perm a).mem_iff,List.mem_filterMap]
  constructor
  · rintro ⟨j,m,h⟩
    simp [arrive] at h
    obtain ⟨n,rfl⟩ := h
    exact ⟨m,n⟩
  · rintro ⟨m,k⟩; exact ⟨_,m,by simp [arrive,k]⟩

theorem output : (i,v)∈d.outs a ↔ i∈d.ids ∧ d.pin i (!a i)=some (opposite v) := by
  rw [d.out_eq,List.mem_filterMap]
  constructor
  · rintro ⟨j,m,h⟩
    simp [send] at h
    obtain ⟨w,n,rfl,rfl⟩ := h
    exact ⟨m,by simpa using n⟩
  · rintro ⟨m,k⟩;exact ⟨_,m,by simp [send,k]⟩

private theorem subset (s : List Nat) (a : Choice) :
    ((s.filterMap (d.arrive a)).map Prod.fst).Sublist s := by
  induction s with
  | nil => simp
  | cons i s ih =>
    cases u : d.pin i (a i) with
    | none => rw [List.filterMap_cons_none (show d.arrive a i=none by simp [arrive,u])]
              exact .cons _ ih
    | some v => rw [List.filterMap_cons_some (show d.arrive a i=some (i,v) by simp [arrive,u])]
                exact .cons₂ _ ih

theorem key_nd (a : Choice) : ((d.ins a).map Prod.fst).Nodup :=
  ((d.in_perm a).symm.map _).nodup ((d.subset _ _).nodup d.unique)

theorem out_nd (a : Choice) : ((d.outs a).map Prod.fst).Nodup := by
  simpa [outs,List.map_map,Function.comp_def,Edge.here] using unique_edges (d.fresh_all a)

theorem in_id {x : Job} (h : x∈d.ins a) : x.1∈d.ids :=
  (d.labels a).mem_iff.mp (used_label h)

theorem out_id {x : Job} (h : x∈d.outs a) : x.1∈d.ids := by
  cases x;exact (d.output.mp h).1

end Board
end Bicolor.Phase.Incidence
