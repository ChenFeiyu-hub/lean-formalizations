import Phase.Board

/-! A transition bijection has an inverse on exactly its outgoing
addresses. A matching implies balance even if the latter was not assumed. -/
namespace Bicolor.Phase.Incidence
open Directed
open Reading (Choice)
set_option maxHeartbeats 1500000

theorem implied_balance {q : Jobs} {l : Edges} {f : Map} (h : bijective q l f) :
    balanced q l := by
  intro v
  have a (t : Jobs) : enter v (t.map (assign f))=enter v t := by
    induction t with
    | nil => rfl
    | cons x t ih => rw [List.map_cons,enter_cons,ih,enter_cons];rfl
  rw [←a,enter,Routing.total_perm _ h]
  change enter v (l.map Edge.here)=_
  clear h
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons,enter_cons,ih]
    by_cases z : e.src=v
    · simp [unit,Edge.here,z,degree,row,Int.add_comm]
    · simp [unit,Edge.here,z,Ne.symm z,degree,row]

namespace Board
variable {d : Board} {a : Choice} {f g : Map} {x y : Nat} {v : Node}
def paired (d : Board) (a : Choice) (f : Map) := bijective (d.q a) (d.l a) f

def inverse (d : Board) (a : Choice) (f g : Map) :=
  (∀ i v,(i,v)∈d.ins a → (f i,v)∈d.outs a ∧ g (f i)=i) ∧
  (∀ i v,(i,v)∈d.outs a → (g i,v)∈d.ins a ∧ f (g i)=i)

theorem paired.map (h : d.paired a f) (m : (x,v)∈d.ins a) : (f x,v)∈d.outs a :=
  List.Perm.mem_iff h |>.mp (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem paired.inj (h : d.paired a f) {v w : Node} (m : (x,v)∈d.ins a)
    (u : (y,w)∈d.ins a) (z : f x=f y) : x=y := by
  have t : (((d.ins a).map (assign f)).map Prod.fst).Nodup :=
    ((List.Perm.symm h).map Prod.fst).nodup (d.out_nd a)
  have r : ((d.ins a).map (fun j => f j.1)).Nodup := by
    simpa [List.map_map,Function.comp_def,assign] using t
  exact congrArg Prod.fst (Raw.nd_inj r _ m _ u z)

theorem paired.pre (h : d.paired a f) (m : (y,v)∈d.outs a) :
    ∃ x,(x,v)∈d.ins a ∧ f x=y := by
  obtain ⟨⟨x,w⟩,k,r⟩ := List.mem_map.mp ((List.Perm.mem_iff h).mpr m)
  change (f x,w)=(y,v) at r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
  exact ⟨_,k,rfl⟩

theorem paired.back (h : d.paired a f) : ∃ g,d.inverse a f g := by
  let P (i : Nat) := ∃ x v,(x,v)∈d.ins a ∧ f x=i
  classical
  let g (i : Nat) := if h : P i then h.choose else 0
  have inv (x v) (m : (x,v)∈d.ins a) : g (f x)=x := by
    have p : P (f x) := ⟨x,v,m,rfl⟩
    obtain ⟨w,k,z⟩ := p.choose_spec
    unfold g;rw [dif_pos p]
    exact h.inj k m z
  refine ⟨g,fun i v m => ⟨h.map m,inv i v m⟩,?_⟩
  intro i v m
  obtain ⟨x,k,rfl⟩ := h.pre m
  rw [inv _ _ k];exact ⟨k,rfl⟩

theorem inverse.ok (h : d.inverse a f g) : d.paired a f := by
  have p := distinct_of_map (d.key_nd a)
  refine ext_perm (map_distinct p ?_) (distinct_of_map (d.out_nd a)) ?_
  · rintro ⟨x,v⟩ m ⟨y,w⟩ n z
    change (f x,v)=(f y,w) at z
    obtain ⟨k,rfl⟩ := Prod.mk.inj z
    have r := (h.1 _ _ m).2
    rw [k,(h.1 _ _ n).2] at r
    rw [r]
  · rintro ⟨i,v⟩
    constructor
    · rintro p
      obtain ⟨⟨x,w⟩,m,r⟩ := List.mem_map.mp p
      rw [←r];exact (h.1 _ _ m).1
    · intro m
      obtain ⟨n,u⟩ := h.2 _ _ m
      exact List.mem_map.mpr ⟨_,n,by simp [assign,u]⟩

def key (d : Board) (a : Choice) (x : Nat) := ∃ v,(x,v)∈d.ins a
def out (d : Board) (a : Choice) (x : Nat) := ∃ v,(x,v)∈d.outs a

theorem paired.out (h : d.paired a f) (m : d.key a x) : d.out a (f x) := by
  obtain ⟨_,m⟩ := m;exact ⟨_,h.map m⟩

theorem key.label (h : d.key a x) : x∈d.ids := by obtain ⟨_,m⟩ := h;exact d.in_id m
theorem out.label (h : d.out a x) : x∈d.ids := by obtain ⟨_,m⟩ := h;exact d.out_id m

theorem key_eq : d.key a x ↔ x∈keys (d.q a) (d.l a) := by
  constructor
  · rintro ⟨v,h⟩;exact List.mem_map.mpr ⟨_,h,rfl⟩
  · intro m
    obtain ⟨⟨i,v⟩,h,rfl⟩ := List.mem_map.mp m
    exact ⟨_,h⟩

end Board
end Bicolor.Phase.Incidence
