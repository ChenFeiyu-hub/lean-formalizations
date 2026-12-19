import Phase.Errors

/-! A concrete transition table admits a presentation for the reading
theorem. Its compatibility and error predicates refer to the same labelled
addresses as the board. -/
namespace Bicolor.Phase.Incidence
open Directed
open Reading (Choice Walk Visit)
set_option maxHeartbeats 1600000

def letter (a : Choice) (i : Nat) : Visit := ⟨i,a i⟩
def Line.read (w : Line) (a : Choice) (k : Reading.Kind) : Walk :=
  ⟨letter a w.head,w.rest.map (letter a),k⟩
theorem Line.visits (w : Line) (a : Choice) (k : Reading.Kind) :
    (w.read a k).visits=w.word.map (letter a) := rfl
theorem Line.names (w : Line) (a : Choice) (k : Reading.Kind) :
    (w.read a k).names=w.word := by
  simp [Walk.names,visits,List.map_map,Function.comp_def,letter]
theorem Line.follows (w : Line) (a b : Choice) (k : Reading.Kind) :
    (w.read a k).compatible b ↔ w.mono (turn a b) := by
  rw [Walk.coherent,visits]
  constructor
  · intro h i m;exact h _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  · intro h x m
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
    exact h i r

namespace Board
variable (d : Board) (a : Choice)
def story (w : Line) : Walk := w.read a (.line (d.red w.head (!a w.head)) (d.red w.last (a w.last)))

theorem story_wrong (w : Line) (b : Choice) :
    (d.story a w).wrong b=d.leftCost a b w.head+d.rightCost a b w.last := by
  have k : (d.story a w).last=letter a w.last := by
    unfold Walk.last story
    simp only [Line.visits,List.getLast_map];rfl
  unfold Walk.wrong
  rw [k]
  rfl

theorem story_names (ws : List Line) :
    Reading.names (ws.map (d.story a))=ws.flatMap Line.word := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (d.story a w).names++Reading.names (ws.map (d.story a))=_
    rw [ih,story,Line.names,List.flatMap_cons]

theorem story_circles (ws : List Line) : Reading.circles (ws.map (d.story a))=0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change 0+Reading.circles (ws.map (d.story a))=0
    omega

theorem story_compat (ws : List Line) (b : Choice) :
    Reading.compatible (ws.map (d.story a)) b ↔ uniform ws (turn a b) := by
  constructor
  · intro h w m
    exact (Line.follows w a b _).mp (h _ (List.mem_map.mpr ⟨w,m,rfl⟩))
  · intro h v m
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp m
    exact (Line.follows w a b _).mpr (h w t)

theorem story_sum (ws : List Line) (b : Choice) :
    Reading.contrary (ws.map (d.story a)) b =
      ((ws.map Line.head).map (d.leftCost a b)).sum+
      ((ws.map Line.last).map (d.rightCost a b)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (d.story a w).wrong b+Reading.contrary (ws.map (d.story a)) b=_
    rw [d.story_wrong,ih]
    simp only [List.map_cons,List.sum_cons];omega

def rings : Option Nat → Nat | none => 0 | some _ => 1
structure Presents (c : Option Nat) (f : Map) (ws : List Walk) : Prop where
  labels : (Reading.names ws).Perm d.ids
  closed : Reading.circles ws=rings c
  compat : ∀ b,Reading.compatible ws b ↔ d.aligned a b f
  violation : ∀ b,Reading.contrary ws b=d.errors b

variable {d a} {f : Map}
theorem linear (p : d.route a none f) : ∃ ws,d.Presents a none f ws := by
  obtain ⟨w,h⟩ := line_solve (d.fresh_all a) (path_iff.mp p) rfl
  refine ⟨w.map (d.story a),?_,d.story_circles a _,?_,?_⟩
  · rw [story_names];exact h.full.trans (d.labels a)
  · intro b;rw [story_compat,h.same]
    unfold aligned; simp only [key_eq]
  · intro b
    rw [story_sum,h.start,permsum h.last,d.sides a b]

end Board
end Bicolor.Phase.Incidence
