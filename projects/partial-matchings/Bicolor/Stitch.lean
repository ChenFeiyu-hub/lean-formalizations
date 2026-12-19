import Bicolor.Routing

namespace Bicolor.Routing
set_option maxHeartbeats 1000000
open Hue

def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x::xs => f x + total f xs

theorem total_perm {α : Type} (f : α → Int) {xs ys} (p : xs.Perm ys) :
    total f xs = total f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]
  | swap => simp [total,Int.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

def bal (p : Pin) (a : Arc) : Int :=
  (if a.src = some p then 1 else 0) - (if a.dst = some p then 1 else 0)

def Balanced (xs : List Arc) := ∀ p, total (bal p) xs = 0
def Valid (xs : List Arc) := ∀ a ∈ xs, a.ok
def Done (xs : List Arc) := ∀ a ∈ xs, a.src = a.dst

theorem Valid.perm {xs ys : List Arc} (h : Valid xs) (p : xs.Perm ys) : Valid ys :=
  fun a ha => h a (p.mem_iff.mpr ha)

theorem Valid.cons {x : Arc} {xs} (h : Valid (x::xs)) : x.ok ∧ Valid xs :=
  ⟨h _ (.head _),fun _ ha => h _ (.tail _ ha)⟩

theorem Arc.ok_join {x y : Arc} (h : x.ok) (k : y.ok) : (x.join y).ok := by
  constructor
  · intro p hp
    have e := h.1 p hp
    simp only [Arc.join,Hue.merge]
    split
    · exact e
    · simp [Hue.has,Hue.r,Hue.b]
  · intro p hp
    have e := k.2 p hp
    simp only [Arc.join,Hue.merge]
    split
    · rename_i he; rw [he]; exact e
    · simp [Hue.has,Hue.r,Hue.b]

/-- Each contraction consumes exactly one finish and one start of
    the same color on opposite faces. A self-ended walk closes at stop. -/
inductive Thread : List Arc → List Arc → Prop where
  | stop {xs} : Done xs → Thread xs xs
  | join {xs ys : List Arc} {x y rest} (p : Pin) (perm : xs.Perm (x::y::rest))
      (h : x.dst = some p) (k : y.src = some p) (meet : x.hue.meet y.hue = true)
      (next : Thread (x.join y::rest) ys) : Thread xs ys

theorem finds (p : Pin) (xs : List Arc) :
    (0 < total (bal p) xs → ∃ x ∈ xs, x.src = some p) ∧
    (total (bal p) xs < 0 → ∃ x ∈ xs, x.dst = some p) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    constructor
    · intro h
      by_cases k : x.src = some p
      · exact ⟨x,.head _,k⟩
      · obtain ⟨a,u,v⟩ := ih.1 (by simp [total,bal,k] at h; split at h <;> omega)
        exact ⟨a,.tail _ u,v⟩
    · intro h
      by_cases k : x.dst = some p
      · exact ⟨x,.head _,k⟩
      · obtain ⟨a,u,v⟩ := ih.2 (by simp [total,bal,k] at h; split at h <;> omega)
        exact ⟨a,.tail _ u,v⟩

theorem next_pair {xs : List Arc} (b : Balanced xs) (d : ¬Done xs) :
    ∃ (x y : Arc) (rest : List Arc) (p : Pin), xs.Perm (x::y::rest) ∧ x.dst = some p ∧ y.src = some p := by
  unfold Done at d
  simp only [Classical.not_forall,not_imp] at d
  obtain ⟨x,hx,h⟩ := d
  have r := List.perm_cons_erase hx
  cases e : x.dst with
  | some p =>
    have z := b p
    rw [total_perm _ r] at z
    have ne : x.src ≠ some p := by rw [←e]; exact h
    simp [total,bal,ne,e] at z
    obtain ⟨y,k,m⟩ := (finds p (xs.erase x)).1 (by omega)
    exact ⟨x,y,_,p,r.trans ((List.perm_cons_erase k).cons x),e,m⟩
  | none =>
    cases w : x.src with
    | none => exact False.elim (h (w.trans e.symm))
    | some p =>
      have z := b p
      rw [total_perm _ r] at z
      simp [total,bal,e,w] at z
      obtain ⟨y,k,m⟩ := (finds p (xs.erase x)).2 (by omega)
      exact ⟨y,x,_,p,(r.trans ((List.perm_cons_erase k).cons x)).trans
        (.swap y x _),m,w⟩

theorem bal_join {x y : Arc} {p : Pin} (h : x.dst = some p) (k : y.src = some p) (q : Pin) :
    bal q x + bal q y = bal q (x.join y) := by
  simp only [bal,Arc.join,h,k]
  omega

theorem can_thread (xs : List Arc) (v : Valid xs) (b : Balanced xs) :
    ∃ ys, Thread xs ys := by
  classical
  by_cases d : Done xs
  · exact ⟨xs,.stop d⟩
  obtain ⟨x,y,t,p,r,h,k⟩ := next_pair b d
  have ⟨vx,w⟩ := (v.perm r).cons
  have ⟨vy,vt⟩ := w.cons
  have meet : x.hue.meet y.hue = true := by
    have hx := vx.2 p h
    have hy := vy.1 p k
    cases e : p.1 <;> simp [Hue.has,e] at hx hy <;> simp [Hue.meet,hx,hy]
  have va : Valid (x.join y::t) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | l
    · exact Arc.ok_join vx vy
    · exact vt _ l
  have ba : Balanced (x.join y::t) := by
    intro q
    have old := b q
    rw [total_perm _ r,total,total,←Int.add_assoc,bal_join h k] at old
    exact old
  have dec : (x.join y::t).length < xs.length := by rw [r.length_eq]; simp
  obtain ⟨ys,u⟩ := can_thread _ va ba
  exact ⟨_,.join p r h k meet u⟩
termination_by xs.length

theorem Thread.done {xs ys} (p : Thread xs ys) : Done ys := by
  induction p with
  | stop d => exact d
  | join _ _ _ _ _ _ ih => exact ih

theorem Thread.needs {xs ys} (p : Thread xs ys) :
    Needs (xs.map Arc.mark) = Needs (ys.map Arc.mark) := by
  induction p with
  | stop => rfl
  | @join xs ys x y rest p r h k l _ ih =>
    have e : (x.join y).mark = x.mark.join y.mark := by
      simp [Arc.join,Arc.mark,Mark.join,h,k]
    unfold Needs
    rw [feet_perm (r.map _)]
    simp only [List.map_cons] at ih ⊢
    rw [e] at ih
    exact (needs_merge _ _ _ l).trans ih

theorem Thread.balanced {xs ys} (p : Thread xs ys) : Balanced xs := by
  induction p with
  | @stop xs d =>
    intro q
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      specialize ih (fun y hy => d y (.tail _ hy))
      have e := d x (.head _)
      simp [total,bal,e,ih]
  | join _ r h k _ _ ih =>
    intro q
    rw [total_perm _ r,total,total,←Int.add_assoc,bal_join h k]
    exact ih q

end Bicolor.Routing
