import Phase.Cofactor

/-! A permutation of the labelled arcs is a single circuit precisely when
there is a strict linear progress measure except at the marked transition.
The cut uses a new label for the first incoming task only. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node
open Routing
variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v w : Node}

variable {k : Nat}

def circuit (e : Edge) (l : Edges) (f : Map) :=
  bijective [] (e::l) f ∧
  ∃ d : Nat → Nat,∀ x∈inputs [] (e::l),x.1≠e.label → d x.1<d (f x.1)

def restore (k : Nat) (e : Edge) (n : Nat) := if n=k then e.label else n
def pull (k : Nat) (e : Edge) (f : Map) : Map := fun n => f (restore k e n)
def close (k : Nat) (e : Edge) (c : Code) : Code :=
  c.map (fun a => (restore k e a.1,a.2))

theorem old_inputs (h : e.dst=some w) (l : Edges) :
    inputs [] (e::l)=(e.label,w)::inputs [] l := by
  simp [inputs,List.filterMap_cons,Edge.go,h]

theorem new_inputs (k : Nat) (e : Edge) (l : Edges) (w : Node) :
    inputs (origin k w) (stop e::l)=(k,w)::inputs [] l := rfl

theorem cut_fresh (h : fresh [] (e::l)) (n : k∉names [] (e::l)) (w : Node) :
    fresh (origin k w) (stop e::l) := List.nodup_cons.mpr ⟨n,h⟩

theorem drop_name {a : Job} (h : fresh [] (e::l)) (m : a∈inputs [] l) :
    a.1≠e.label := by
  have p := (List.nodup_cons.mp (unique_edges h)).1
  exact fun z => p (z ▸ (show a.1∈l.map Edge.label from used_label m))

theorem new_name {a : Job} (n : k∉names [] (e::l)) (m : a∈inputs [] l) : a.1≠k :=
  fun t => n (List.mem_cons_of_mem _ (t ▸ (show a.1∈l.map Edge.label from used_label m)))

theorem reassign (h : e.dst=some w) (n : k∉names [] (e::l)) (f : Map) :
    bijective [] (e::l) f ↔ bijective (origin k w) (stop e::l) (pull k e f) := by
  have t : (inputs [] l).map (assign (pull k e f))=(inputs [] l).map (assign f) := by
    apply List.map_congr_left
    intro a m;simp [assign,pull,restore,new_name n m]
  simp only [bijective,old_inputs h,new_inputs,List.map_cons,t]
  have p : assign (pull k e f) (k,w)=assign f (e.label,w) := by simp [assign,pull,restore]
  rw [p]
  rfl

theorem circuit_iff (h : fresh [] (e::l)) (s : e.dst=some w)
    (n : k∉names [] (e::l)) (f : Map) :
    circuit e l f ↔ legal (origin k w) (stop e::l) (pull k e f) := by
  unfold circuit legal
  rw [reassign s n,old_inputs s,acyclic,new_inputs]
  apply and_congr_right
  intro b
  constructor
  · rintro ⟨d,p⟩
    refine ⟨fun i => if i=k then 0 else d i+1,?_⟩
    intro a m
    have g : pull k e f a.1≠k := by
      have z := b.mem_iff.mp (List.mem_map.mpr ⟨a,m,rfl⟩)
      obtain ⟨x,v,t⟩ := List.mem_map.mp z
      have y : x.label=pull k e f a.1 := congrArg Prod.fst t
      exact fun eq => n (show k∈(stop e::l).map Edge.label from List.mem_map.mpr ⟨_,v,y.trans eq⟩)
    simp only [if_neg g]
    rcases List.mem_cons.mp m with rfl|m
    · simp
    · have a₁ := new_name n m
      have a₂ := p a (.tail _ m) (drop_name h m)
      simp [a₁,pull,restore,a₂]
  · rintro ⟨d,p⟩
    refine ⟨d,?_⟩
    intro a m j
    rcases List.mem_cons.mp m with rfl|m
    · exact False.elim (j rfl)
    · simpa [pull,restore,new_name n m] using p a (.tail _ m)

theorem close_records (k : Nat) (e : Edge) (f : Map) (c : Code) :
    records f (close k e c) ↔ records (pull k e f) c := by
  constructor
  · intro h a m;exact h _ (List.mem_map.mpr ⟨a,m,rfl⟩)
  · intro h x m
    obtain ⟨a,p,rfl⟩ := List.mem_map.mp m
    exact h a p

theorem same_original (s : e.dst=some w) (n : k∉names [] (e::l)) (f g : Map) :
    (∀ a∈inputs (origin k w) (stop e::l),pull k e f a.1=pull k e g a.1) ↔
    ∀ a∈inputs [] (e::l),f a.1=g a.1 := by
  rw [old_inputs s,new_inputs]
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨by simpa [pull,restore] using a,fun x m => ?_⟩
    simpa [pull,restore,new_name n m] using b x m
  · rintro ⟨a,b⟩
    refine ⟨by simpa [pull,restore] using a,fun x m => ?_⟩
    simpa [pull,restore,new_name n m] using b x m

end Bicolor.Phase.Directed
