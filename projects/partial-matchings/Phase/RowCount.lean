import Phase.Column

/-! The determinant or principal minor counts distinct undirected
contact relations at fixed orientation, not merely traces of the search. -/
namespace Bicolor.Phase.Incidence.Board
open Directed
open Reading (Choice)
set_option maxHeartbeats 1600000

def determinant (d : Board) (c : Option Nat) (a : Choice) : Int :=
  match c with
  | none => det (lap (d.l a))*Directed.mass (d.l a)
  | some _ => match d.l a with
    | [] => 0
    | e::l => minor (e::l) e.src*Directed.mass (e::l)

noncomputable def term (d : Board) (c : Option Nat) (q : Nat) (a : Choice) : Int := by
  classical
  exact if d.errors a=q ∧ balanced (d.q a) (d.l a) then d.determinant c a else 0

variable {d : Board} {a b : Choice} {q : Nat} {c : Option Nat} {p : Contact}
  {f g : Map}

theorem directed_tables (t : d.mode c) (k : balanced (d.q a) (d.l a)) :
    ∃ s,enumerates s (d.route a c) (d.ins a) (d.determinant c a) := by
  have h := d.fresh_all a
  cases c with
  | none =>
    have r : d.route a none=legal (d.q a) (d.l a) := funext fun _ => propext path_iff
    rw [r,determinant]
    exact ⟨_,open_count h k⟩
  | some x =>
    obtain ⟨u,w,e,l,v,rfl⟩ := t a
    have r : d.route a (some e.label)=circuit e l := funext fun _ => propext (circle_iff u v)
    unfold ins determinant
    rw [r,u,v]
    rw [u,v] at h k
    rw [v] at w
    exact closed_count h k w

theorem same_table : d.graph a f=d.graph a g ↔ ∀ i∈d.ins a,f i.1=g i.1 := by
  rw [graph_unique]
  constructor
  · rintro h ⟨x,v⟩ m; exact h x ⟨v,m⟩
  · rintro h i ⟨v,m⟩;exact h (i,v) m

theorem row_count (t : d.mode c) (q : Nat) (a : Choice) :
    Count (d.accepted c q a) (d.term c q a) := by
  classical
  unfold term
  split
  next u =>
    obtain ⟨s,n,z,r,k,uniq,key⟩ := directed_tables t u.2
    rw [←n]
    let R := fun x p => ∃ f,records f x ∧ d.graph a f=p
    refine Count.transport s z R ?_ ?_ ?_ ?_
    · intro x m
      obtain ⟨f,v⟩ := k x m
      exact ⟨_,f,v,rfl⟩
    · intro p
      constructor
      · rintro ⟨_,f,v,e⟩
        obtain ⟨x,m,w⟩ := (r f).mp v
        exact ⟨x,m,f,w,e⟩
      · rintro ⟨x,m,f,v,e⟩
        exact ⟨u.1,f,(r f).mpr ⟨x,m,v⟩,e⟩
    · rintro x m y j p ⟨f,v,rfl⟩ ⟨g,h,e⟩
      exact uniq f _ m _ j v ((key y j g f h).mpr (same_table.mp e))
    · rintro x m y v ⟨f,k,rfl⟩ ⟨g,j,rfl⟩
      exact same_table.mpr ((key x m f g k).mp j)
  next u =>
    apply Count.zero
    rintro _ ⟨z,_,p,_⟩; exact u ⟨z,implied_balance p.1⟩

theorem replace_word (e : d.ids.map a=d.ids.map b) (h : d.accepted c q a p) :
    d.accepted c q b p := by
  obtain ⟨u,f,k,rfl⟩ := h
  have z := List.map_inj_left.mp e
  have w : d.errors b=d.errors a := by
    unfold errors
    congr 1
    apply List.map_congr_left
    intro i m
    unfold fault;rw [z i m]
  have m : d.aligned a b f := by
    intro i r;simp [turn,z _ r.label,z _ (k.1.out r).label]
  obtain ⟨g,l,j⟩ := k.change m
  exact ⟨w.trans u,g,l,j.symm⟩

theorem reads_at (q : Nat) (c : Option Nat) (a : Choice) (p : Contact) :
    d.accepted c q a p ↔ d.seen c q (d.ids.map a) p := by
  constructor
  · exact fun h => ⟨_,rfl,h⟩
  · rintro ⟨_,e,h⟩;exact replace_word e h

end Bicolor.Phase.Incidence.Board
