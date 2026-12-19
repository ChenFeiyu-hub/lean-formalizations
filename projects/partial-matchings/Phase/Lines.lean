import Phase.Guard

/-! Recover the actual paths of a successful transition table, in the
order of its starting arcs. No ordering factor at the temporary root. -/
namespace Bicolor.Phase.Incidence
open Directed
open Reading (Choice)
set_option maxHeartbeats 1700000

structure Line where
  head : Nat
  rest : List Nat

def Line.word (w : Line) := w.head::w.rest
def Line.last (w : Line) := w.word.getLast (by simp [word])
def Line.mono (w : Line) (u : Choice) := ∀ i∈w.word,u i=u w.head
def Line.put (x : Nat) (w : Line) : Line := ⟨x,w.word⟩
theorem Line.last_put (x : Nat) (w : Line) : (w.put x).last=w.last :=
  List.getLast_cons (by simp [put,word])
theorem Line.mono_put (x : Nat) (w : Line) (u : Choice) :
    (w.put x).mono u ↔ u x=u w.head ∧ w.mono u := by
  constructor
  · intro h;have y := h w.head (.tail _ (.head _))
    exact ⟨y.symm,fun i m => (h i (.tail _ m)).trans y.symm⟩
  · rintro ⟨v,t⟩ i m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    · exact (t i m).trans v.symm

def stopName (e : Edge) := if e.dst.isNone then some e.label else none
def ends (l : Edges) := l.filterMap stopName
def uniform (w : List Line) (u : Choice) := ∀ t∈w,t.mono u

structure RowPath (q : Jobs) (l : Edges) (f : Map) (ws : List Line) : Prop where
  start : ws.map Line.head=q.map Prod.fst
  last : (ws.map Line.last).Perm (ends l)
  full : (ws.flatMap Line.word).Perm (names q l)
  same : ∀ u,uniform ws u ↔ ∀ x∈keys q l,u x=u (f x)

theorem unif (w : Line) (ws : List Line) (u : Choice) :
    uniform (w::ws) u ↔ w.mono u ∧ uniform ws u := by simp [uniform]

variable {q : Jobs} {l : Edges} {f : Map} {e : Edge} {v : Job} {ws : List Line}
theorem key_step (h : e∈l) (v : Job) (t : f v.1=e.label) (q : Jobs) (u : Choice) :
    (∀ x∈keys (v::q) l,u x=u (f x)) ↔ u v.1=u e.label ∧
      (∀ x∈keys (next e q) (l.erase e),u x=u (f x)) := by
  have p := (next_perm h q).map Prod.fst
  change (∀ x∈v.1::keys q l,_) ↔ _
  simp only [List.forall_mem_cons,t]
  apply and_congr_right
  intro _
  exact forall_congr' fun x => imp_congr p.mem_iff Iff.rfl

theorem line_solve {n : Nat} (h : fresh q l) (s : legal q l f) (k : l.length=n) :
    ∃ w,RowPath q l f w := by
  induction n generalizing l q with
  | zero =>
    have z := List.eq_nil_of_length_eq_zero k
    subst l
    have t := s.1.length_eq
    simp [inputs] at t;subst q
    exact ⟨[],rfl,.nil,.nil,by simp [uniform,keys,inputs]⟩
  | succ n ih =>
    cases q with
    | nil => exact False.elim (no_source (by intro r;rw [r] at k;simp at k) s)
    | cons v q =>
      obtain ⟨e,m,t,r⟩ := (good_step h).mp s
      have p := (row_iff.mp m).1
      obtain ⟨w,d⟩ := ih (h.step p) r (by rw [List.length_erase_of_mem p,k];rfl)
      have z : (names q l).Perm (e.label::names q (l.erase e)) :=
        (((List.perm_cons_erase p).map Edge.label).append_left (q.map Prod.fst)).trans List.perm_middle
      have y := (List.perm_cons_erase p).filterMap stopName
      have a := d.start
      cases g : e.dst with
      | none =>
        have x : next e q=q := by simp [next,Edge.go,g]
        rw [x] at a d
        rw [List.filterMap_cons_some (show stopName e=some e.label by simp [stopName,g])] at y
        let b : Line := ⟨v.1,[e.label]⟩
        refine ⟨b::w,by rw [List.map_cons,a];rfl,(List.Perm.cons _ d.last).trans y.symm,
          .cons _ ((List.Perm.cons _ d.full).trans z.symm),?_⟩
        intro u
        have b₀ : b.mono u ↔ u v.1=u e.label := by simp [b,Line.mono,Line.word,eq_comm]
        rw [unif,b₀,d.same,key_step p v t,x]
      | some i =>
        have x : next e q=(e.label,i)::q := by simp [next,Edge.go,g]
        rw [x] at a d
        rw [List.filterMap_cons_none (show stopName e=none by simp [stopName,g])] at y
        cases w with
        | nil => simp at a
        | cons b w =>
          obtain ⟨u,r⟩ := List.cons.inj a
          change b.head=e.label at u
          refine ⟨b.put v.1::w,by rw [List.map_cons,r];rfl,?_,?_,?_⟩
          · rw [List.map_cons,Line.last_put]
            exact d.last.trans y.symm
          · exact .cons _ (d.full.trans z.symm)
          · intro c
            rw [unif,Line.mono_put,u,and_assoc,←unif,d.same,key_step p v t,x]

end Bicolor.Phase.Incidence
