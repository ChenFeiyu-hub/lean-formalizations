import Phase.PairCount

/-! An intrinsic definition of a perfect physical pairing. An endpoint
is (fragment name, address bit). Neither arc lists nor successor tables
occur in the four requirements on the relation. -/
namespace Bicolor.Phase.Incidence.Board
open Directed
open Reading (Choice)
set_option maxHeartbeats 1600000

structure Perfect (d : Board) (p : Contact) : Prop where
  sym : ∀ x i y j,p x i y j → p y j x i
  valid : ∀ x i y j,p x i y j →
    x∈d.ids ∧ y∈d.ids ∧ ∃ v,d.pin x i=some v ∧ d.pin y j=some (opposite v)
  total : ∀ x∈d.ids,∀ i v,d.pin x i=some v → ∃ y j,p x i y j
  once : ∀ x i y j z k,p x i y j → p x i z k → y=z ∧ j=k

def consistent (p : Contact) (a : Choice) :=
  ∀ x i y j,p x i y j → (i=a x ∧ j=(!a y)) ∨ (j=a y ∧ i=(!a x))

def stopsAt (p : Contact) (a : Choice) (c : Option Nat) :=
  ∃ r : Map,∀ x y,p x (a x) y (!a y) → c≠some x → r x<r y

def admissible (d : Board) (c : Option Nat) (q : Nat) (p : Contact) :=
  d.Perfect p ∧ ∃ a,d.errors a=q ∧ consistent p a ∧ stopsAt p a c

variable {d : Board} {a : Choice} {f : Map} {p : Contact}
  {x y : Nat} {i j : Bool} {v : Node} {c : Option Nat} {q : Nat}
theorem valid_pair (k : d.paired a f) (h : d.forward a f x i y j) :
    x∈d.ids ∧ y∈d.ids ∧ ∃ v,d.pin x i=some v ∧ d.pin y j=some (opposite v) := by
  obtain ⟨⟨v,m⟩,rfl,rfl,rfl⟩ := h
  obtain ⟨r,t⟩ := d.input.mp m
  obtain ⟨s,u⟩ := d.output.mp (k.map m)
  exact ⟨r,s,v,t,u⟩

theorem paired.perfect (k : d.paired a f) : d.Perfect (d.graph a f) := by
  constructor
  · exact fun _ _ _ _ h => Or.symm h
  · intro x i y j h
    rcases h with h|h
    · exact valid_pair k h
    · obtain ⟨u,w,v,r,t⟩ := valid_pair k h
      exact ⟨w,u,_,t,by simpa using r⟩
  · intro x m i v t
    by_cases h : i=a x
    · subst i;exact ⟨_,_,touch ⟨v,d.input.mpr ⟨m,t⟩⟩⟩
    · have z : i=(!a x) := by cases i <;> cases w : a x <;> simp_all
      subst i
      have b : (x,opposite v)∈d.outs a := d.output.mpr ⟨m,by simpa using t⟩
      obtain ⟨y,r,u⟩ := k.pre b
      exact ⟨y,a y,.inr ⟨⟨_,r⟩,u,rfl,rfl⟩⟩
  · intro x i y j z l h s
    rcases h with ⟨_,rfl,rfl,rfl⟩|⟨⟨v,m⟩,rfl,rfl,rfl⟩
    · rcases s with ⟨_,r,t,w⟩|⟨_,r,t,w⟩
      · rw [w,r];simp
      · cases z : a x <;> simp [z] at w
    · rcases s with ⟨_,r,t,w⟩|⟨⟨v',n⟩,r,t,w⟩
      · cases z : a (f y) <;> simp [z] at t
      · have eq := k.inj m n r.symm;rw [eq,t];simp

theorem consistent_graph (d : Board) (a : Choice) (f : Map) : consistent (d.graph a f) a :=
  fun _ _ _ _ h => h.elim (fun u => .inl u.2.2) (fun u => .inr u.2.2)

theorem stop_iff : stopsAt (d.graph a f) a c ↔ d.orderOK a f c := by
  apply exists_congr
  intro r
  constructor
  · exact fun h x m => h _ _ (touch m)
  · intro h x y m k
    rcases m with ⟨p,rfl,_⟩|⟨_,_,_,s⟩
    · exact h _ p k
    · cases v : a x <;> simp [v] at s

theorem Perfect.select (h : d.Perfect p) :
    ∃ g : Nat → Bool → Nat × Bool,∀ x∈d.ids,∀ i v,d.pin x i=some v →
      p x i (g x i).1 (g x i).2 := by
  classical
  let r := fun x i => ∃ y : Nat × Bool,p x i y.1 y.2
  let g := fun x i => if m : r x i then m.choose else (0,false)
  refine ⟨g,?_⟩
  intro x k i v t
  obtain ⟨y,j,w⟩ := h.total _ k _ _ t
  have z : r x i := ⟨(y,j),w⟩
  unfold g;rw [dif_pos z];exact z.choose_spec

end Bicolor.Phase.Incidence.Board
