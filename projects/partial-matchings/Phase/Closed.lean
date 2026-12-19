import Phase.Circuit

/-! A complete certificate for the directed single-circuit count. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node
open Routing
variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v w : Node}

variable {k : Nat}
def routes (k : Nat) (w : Node) (e : Edge) (l : Edges) :=
  schedules (stop e::l).length (origin k w) (stop e::l)

theorem restored (h : fresh [] (e::l)) (n : k∉names [] (e::l)) {c : Code}
    (m : c∈routes k w e l) : ∃ f,records f (close k e c) := by
  obtain ⟨g,r⟩ := produces (cut_fresh h n w) m
  let f : Map := fun x => if x=e.label then g k else g x
  refine ⟨f,(close_records _ _ _ _).mpr ((same_restricted m r).mpr ?_)⟩
  rw [new_inputs]
  intro a p
  rcases List.mem_cons.mp p with rfl|p
  · simp [f,pull,restore]
  · simp [f,pull,restore,new_name n p,drop_name h p]

theorem glue (h : fresh [] (e::l)) (n : k∉names [] (e::l)) (w : Node)
    (a : Code) (p : a∈routes k w e l) (b : Code) (q : b∈routes k w e l)
    (t : close k e a=close k e b) : a=b := by
  obtain ⟨f,r⟩ := restored h n p
  have y := (close_records _ _ _ _).mp r
  rw [t] at r
  exact canonical (cut_fresh h n w) p q y ((close_records _ _ _ _).mp r)

def circle_tables (k : Nat) (w : Node) (e : Edge) (l : Edges) :=
  (routes k w e l).map (close k e)

theorem marked_count (h : fresh [] (e::l)) (b : balanced [] (e::l))
    (a : sealed (e::l)) (s : e.dst=some w) (n : k∉names [] (e::l)) :
    enumerates (circle_tables k w e l) (circuit e l) (inputs [] (e::l))
      (minor (e::l) e.src*mass (e::l)) := by
  have fr := cut_fresh h n w
  have ct : ((routes k w e l).length:Int)=weight (stop e::l) :=
    directed_count (cut_balanced b s k) rfl
  refine ⟨?_,Raw.nd_map (no_duplicates fr _) (glue h n w),?_,?_,?_,?_⟩
  · rw [circle_tables,List.length_map,ct,cut_weight b a s]
  · intro f
    rw [circuit_iff h s n f,legal_iff fr rfl]
    constructor
    · rintro ⟨c,m,r⟩
      exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,(close_records _ _ _ _).mpr r⟩
    · rintro ⟨c,m,r⟩
      obtain ⟨x,d,rfl⟩ := List.mem_map.mp m
      exact ⟨_,d,(close_records _ _ _ _).mp r⟩
  · intro c m
    obtain ⟨x,d,rfl⟩ := List.mem_map.mp m
    exact restored h n d
  · intro f c m t p r z
    obtain ⟨x,d,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,v,rfl⟩ := List.mem_map.mp p
    exact congrArg (close k e) (canonical fr d v
      ((close_records _ _ _ _).mp r) ((close_records _ _ _ _).mp z))
  · intro c m f g r
    obtain ⟨x,d,rfl⟩ := List.mem_map.mp m
    rw [close_records] at *
    exact (same_restricted d r).trans (same_original s n f g)

theorem unused (t : List Nat) : t.sum+1∉t := by
  have bound (l : List Nat) (x : Nat) (h : x∈l) : x≤l.sum := by
    induction l with
    | nil => simp at h
    | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|m
      · omega
      · have := ih m;omega
  intro h;have := bound _ _ h;omega

theorem closed_count (h : fresh [] (e::l)) (b : balanced [] (e::l)) (a : sealed (e::l)) :
    ∃ z,enumerates z (circuit e l) (inputs [] (e::l)) (minor (e::l) e.src*mass (e::l)) := by
  obtain ⟨w,s⟩ := a e (.head _)
  exact ⟨_,marked_count h b a s (unused _)⟩

end Bicolor.Phase.Directed
