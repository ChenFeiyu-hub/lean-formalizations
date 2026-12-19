import Bicolor.Minimum
namespace Bicolor

/-! Read a circuit as successive pairs of F,G segments. The colors
    repeat cyclically, so a pair that closes on itself has equal or
    reversed port colors and equal internal length parity. -/
namespace Circuit
structure Pair where
  f : Nat
  g : Nat
  start : Bool
  middle : Bool
  finish : Bool
  fp : f%2 = if start = middle then 1 else 0
  gp : g%2 = if middle = finish then 1 else 0

def length : List Pair → Nat
  | [] => 0
  | p::ps => p.f+p.g+2+length ps

def chain : List Pair → Prop
  | [] | [_] => True
  | p::q::ps => p.finish=q.start ∧ chain (q::ps)

def closed : List Pair → Prop
  | [] => False
  | [p] => p.start = p.finish
  | p::q::ps => p.finish=q.start ∧
    (match ps.getLast? with | none => q.finish | some t => t.finish) = p.start ∧
    chain (q::ps)

inductive Shape : List Pair → Prop where
  | common (p : Pair) (z : p.f=0) (w : p.g=0) : Shape [p]
  | units (p : Pair) (u : p.f=1) (v : p.g=1) (c : p.start=p.middle) : Shape [p]
  | fTwo (p : Pair) (u : p.f=2) (v : p.g=0) : Shape [p]
  | gTwo (p : Pair) (u : p.f=0) (v : p.g=2) : Shape [p]
  | allCross (p q : Pair) (z : p.f+p.g+q.f+q.g=0) : Shape [p,q]

theorem classify {ps : List Pair} (c : closed ps) (h : length ps ≤ 4) : Shape ps := by
  match ps with
  | [] => exact False.elim c
  | [p] =>
    change p.start = p.finish at c
    simp only [length] at h
    have u := p.fp
    have v := p.gp
    by_cases t : p.start=p.middle
    · rw [if_pos t] at u
      rw [if_pos (t.symm.trans c)] at v
      exact .units p (by omega) (by omega) t
    · rw [if_neg t] at u
      rw [if_neg (fun w => t (c.trans w.symm))] at v
      by_cases a : p.f=0
      · by_cases b : p.g=0
        · exact .common p a b
        · exact .gTwo p a (by omega)
      · exact .fTwo p (by omega) (by omega)
  | [p,q] =>
    simp only [length] at h
    exact .allCross p q (by omega)
  | p::q::r::t => simp only [length] at h; omega

def room (f : Face) (s : Short) (zf wf : Int) (n : Nat) (c : Bool) : Prop :=
  (n=0 → 0 < zf) ∧ (n=2 → 0 < wf) ∧
  (n=1 → if c then s.hr < f.r1 else s.hb < f.b1)

def Available (x : Cut) (s : Short) (ps : List Pair) : Prop :=
  ∀ p ∈ ps, room x.f s (x.f.z-s.k-s.g2-2*s.p) (x.f.w-s.f2) p.f p.middle ∧
    room x.g s (x.g.z-s.k-s.f2-2*s.p) (x.g.w-s.g2) p.g p.middle

theorem long {x : Cut} {s : Short} {ps : List Pair}
    (e : Exhausted x s) (a : Available x s ps) (c : closed ps) : 4 < length ps := by
  apply Classical.byContradiction
  intro h
  have z := classify c (by omega)
  simp only [Exhausted] at e
  cases z with
  | units p u v w =>
    have ⟨l,r⟩ := a p (by simp)
    have i := l.2.2 u
    have j := r.2.2 v
    cases y : p.middle <;> simp [y] at i j <;> omega
  | common p u v | fTwo p u v | gTwo p u v =>
    have k := a p (by simp)
    simp only [room] at k
    omega
  | allCross p q z =>
    have k := a p (by simp)
    simp only [room] at k
    omega

theorem canonical_long {x : Cut} {ps : List Pair}
    (a : Available x (canonical x) ps) (c : closed ps) : 4 < length ps :=
  long (exhausted x) a c
end Circuit
end Bicolor
