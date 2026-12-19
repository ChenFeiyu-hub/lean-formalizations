import Phase.Contacts

/-! The directed construction and the intrinsic definition of a named
matching have exactly the same image. This is the residual (single
component, short pieces already chosen) theorem. -/
namespace Bicolor.Phase.Incidence.Board
open Directed
open Reading (Choice)
set_option maxHeartbeats 1700000
variable {d : Board} {a : Choice} {p : Contact} {x y : Nat} {i j : Bool}
  {v : Node} {c : Option Nat} {q : Nat}

theorem consistent.follow (s : consistent p a) (m : p x (a x) y j) : j=(!a y) := by
  rcases s _ _ _ _ m with h|h
  · exact h.2
  · have e := h.2;cases z : a x <;> simp [z] at e

theorem consistent.before (s : consistent p a) (m : p x (!a x) y j) : j=a y := by
  rcases s _ _ _ _ m with h|h
  · have e := h.1;cases z : a x <;> simp [z] at e
  · exact h.1

theorem Perfect.access (h : d.Perfect p) (m : p x i y j) (t : d.pin x i=some v) :
    y∈d.ids ∧ d.pin y j=some (opposite v) := by
  obtain ⟨_,k,w,r,b⟩ := h.valid _ _ _ _ m
  have e := Option.some.inj (r.symm.trans t)
  exact ⟨k,e ▸ b⟩

theorem Perfect.lift (h : d.Perfect p) (s : consistent p a) :
    ∃ f,d.paired a f ∧ d.graph a f=p := by
  obtain ⟨m,r⟩ := h.select
  let f : Map := fun x => (m x (a x)).1
  let g : Map := fun x => (m x (!a x)).1
  have fw (x v) (w : (x,v)∈d.ins a) : p x (a x) (f x) (!a (f x)) := by
    obtain ⟨b,t⟩ := d.input.mp w
    have e := r _ b _ _ t
    rw [s.follow e] at e
    exact e
  have bw (x v) (w : (x,v)∈d.outs a) : p x (!a x) (g x) (a (g x)) := by
    obtain ⟨b,t⟩ := d.output.mp w
    have e := r _ b _ _ t
    rw [s.before e] at e
    exact e
  have z : d.inverse a f g := by
    constructor
    · intro x v w
      have e := fw x v w
      have u := d.output.mpr (h.access e (d.input.mp w).2)
      exact ⟨u,(h.once _ _ _ _ _ _ (bw _ _ u) (h.sym _ _ _ _ e)).1⟩
    · intro x v w
      have e := bw x v w
      have u : (g x,v)∈d.ins a := d.input.mpr (by simpa using h.access e (d.output.mp w).2)
      exact ⟨u,(h.once _ _ _ _ _ _ (fw _ _ u) (h.sym _ _ _ _ e)).1⟩
  have allowed (x i y j) (t : d.forward a f x i y j) : p x i y j := by
    obtain ⟨⟨v,k⟩,rfl,rfl,rfl⟩ := t
    exact fw x v k
  have necessary (x i y j) (t : p x i y j) (k : i=a x) : d.forward a f x i y j := by
    subst i
    obtain ⟨b,_,v,w,_⟩ := h.valid _ _ _ _ t
    have u : (x,v)∈d.ins a := d.input.mpr ⟨b,w⟩
    exact ⟨⟨v,u⟩,(h.once _ _ _ _ _ _ (fw x v u) t).1,rfl,s.follow t⟩
  refine ⟨f,z.ok,?_⟩
  funext x i y j
  apply propext
  constructor
  · exact fun e => e.elim (allowed _ _ _ _) (fun k => h.sym _ _ _ _ (allowed _ _ _ _ k))
  · intro t
    rcases s _ _ _ _ t with b|b
    · exact .inl (necessary _ _ _ _ t b.1)
    · exact .inr (necessary _ _ _ _ (h.sym _ _ _ _ t) b.1)

theorem intrinsic : d.matching c q p ↔ d.admissible c q p := by
  constructor
  · rintro ⟨a,z,f,k,rfl⟩
    exact ⟨k.1.perfect,a,z,consistent_graph _ _ _,stop_iff.mpr k.2⟩
  · rintro ⟨h,a,z,s,r⟩
    obtain ⟨f,k,rfl⟩ := h.lift s
    exact ⟨a,z,f,⟨k,stop_iff.mp r⟩,rfl⟩

theorem named_count (u : d.lower q) (t : d.mode c) {b : Word → Choice} (h : d.complete b) :
    ∃ s,Exact s (d.admissible c q) ∧
      d.orientationSum c q b=(s.length:Int)*(2:Int)^(q+rings c) := by
  obtain ⟨l,w,v⟩ := exact_count u t h
  exact ⟨l,⟨w.distinct,fun _ => (w.covers _).trans intrinsic⟩,v⟩

end Bicolor.Phase.Incidence.Board
