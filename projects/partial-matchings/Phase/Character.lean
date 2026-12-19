import Phase.Position

/-! An exact criterion on the undirected physical wiring. No reading, rank or preferred head of a cycle is part of the counted object. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

def meets (t : Nat → Tile) (l : List Nat) (q c : Int) (p : Contact) :=
  Fit t l p ∧ ∃ u,Scheme t p l u ∧ u.u=q ∧ rings u=c

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}

theorem anchor_count (l : List Tile) (w : Fit (tiles l) (board l).ids p)
    (h : Scheme (tiles l) p (board l).ids u) {f : Choice}
    (c : consistent p f) (b : stopsAt p f (anchor l)) :
    rings u=(Board.rings (anchor l):Int) := by
  have k := h.limit w w.nd c b
  cases m : anchor l with
  | none =>
    rw [m] at k
    rcases k with v|⟨_,_,_,v⟩
    · exact v
    · cases v
  | some z =>
    obtain ⟨a,g⟩ := place m
    rcases k with v|v
    · rw [h.none_left g v] at a;cases a
    · exact v.1

theorem criterion (l : List Tile) (p : Contact) :
    assembly l p ↔ meets (tiles l) (board l).ids (oddMin l) (Board.rings (anchor l)) p := by
  constructor
  · rintro ⟨v,f,q,c,g⟩
    have w := (fit_board l).mpr v
    obtain ⟨u,h⟩ := w.scheme
    refine ⟨w,u,h,?_,anchor_count l w h c g⟩
    have j := (h.rem w).lower_odd (trace_even (h.trace w))
    rw [recover] at j
    have a := h.mismatch w c
    change mis (tiles l) f (board l).ids=(oddMin l).toNat at q
    have := nonnegQ l
    rw [q] at a
    omega
  · rintro ⟨w,u,h,r,e⟩
    have d : allow (tiles l) (board l).ids u (anchor l) := by
      cases k : anchor l with
      | none => rw [k] at e;exact .inl e
      | some z =>
        rw [k] at e
        exact .inr ⟨e,(place k).2,z,rfl,(place k).1⟩
    obtain ⟨f,b,q,g⟩ := guided h w d
    unfold assembly
    rw [←r,←b]
    exact ⟨(fit_board l).mp w,f,by simp; rfl,q,g⟩

theorem counted (l : List Tile) {b : Codes} (e : (board l).complete b) :
    ∃ n,Count (meets (tiles l) (board l).ids (oddMin l) (Board.rings (anchor l))) n ∧
      Incidence.value l b=n*2^((oddMin l).toNat+Board.rings (anchor l)) := by
  obtain ⟨m,w,v⟩ := component l (mode_ok _) e
  exact ⟨_,⟨m,⟨w.distinct,fun p => (w.covers _).trans (criterion l p)⟩,rfl⟩,v⟩

end Bicolor.Phase.Labels
