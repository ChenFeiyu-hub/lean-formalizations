import Bicolor.Report
namespace Bicolor.Raw
open Routing Edits
set_option maxHeartbeats 1600000

def opened (l : List K) : State := l.map (fun k => Part.P k.len)

theorem opened_counts (l : List K) :
    total oddP (opened l)=oddLen l ∧ total square (opened l)=0 ∧
    total big (opened l)=0 := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons k l ih =>
    simp only [opened,oddLen,List.map_cons,total,oddP,square,big] at *
    simp [ih.1,ih.2.1,ih.2.2]

/-- A double bijection accompanied by the spectrum of its actual
    boundary components. No price or optimality conditions occur here. -/
structure Presented {p : Problem} (a : Analysis p) where
  cs : List Edge
  valid : Bij p.f p.g cs
  spectrum : State
  physical : Parts (a.data.body+bonds cs) spectrum
  shape : Shape a.keys spectrum

namespace Analysis
variable {p : Problem} (a : Analysis p)

theorem present {cs} (v : Bij p.f p.g cs) : ∃ z : Presented a, z.cs=cs := by
  obtain ⟨e,w,k,b⟩ := Sew.ofBonds cs a.data
    (a.left.trans (hole_perm v.1).symm) (a.right.trans (hole_perm v.2).symm)
  obtain ⟨s,u,h⟩ := a.split.source.spectrum w k
  rw [b] at u
  exact ⟨⟨cs,v,s,u,h⟩,rfl⟩

theorem present_shape {s} (h : Shape a.keys s) : ∃ z : Presented a, z.spectrum=s := by
  obtain ⟨e,w,k,u⟩ := h.realize a.split.source
  obtain ⟨cs,v,b⟩ := w.out k a.left a.right
  rw [b] at u
  exact ⟨⟨cs,v,s,u,h⟩,rfl⟩

theorem inputs : p.f.graph+p.g.graph=a.fixed+expandOpen a.data := by
  rw [p.f.parts,p.g.parts,a.a.core,a.b.core,expandOpen,a.left,a.right,fixed,data,db]
  ac_rfl

theorem before {b} (f : Parts a.fixed b) :
    Parts (p.f.graph+p.g.graph) (b++opened a.keys) := by
  rw [a.inputs]
  exact f.plus a.split.source.before

theorem after {b} (f : Parts a.fixed b) (z : Presented a) :
    Parts (full p.f p.g z.cs) (b++z.spectrum) := by
  rw [show full p.f p.g z.cs=a.fixed+(a.data.body+bonds z.cs) by
    rw [full,a.a.core,a.b.core,fixed,data,db];ac_rfl]
  exact f.plus z.physical

theorem base {b} (f : Parts a.fixed b) : a.cut.D0=phi (b++opened a.keys) := by
  apply (a.a.result.plus a.b.result).unique (a.before f).price
  intro i
  rw [deg_add,p.f.degree,p.g.degree,←deg_add]
  exact p.distinct i

theorem ledger {b} (f : Parts a.fixed b) (z : Presented a)
    (y : Completion a.cut) (t : Stats y z.spectrum) :
    Ledger y (b++opened a.keys) (b++z.spectrum) := by
  have h := a.base f
  have i : phi b=a.paid := by
    have r : Simple (p.f.graph+p.g.graph) := by
      intro i
      rw [deg_add,p.f.degree,p.g.degree,←deg_add]
      exact p.distinct i
    rw [a.inputs] at r
    apply f.price.unique a.split.hidden
    intro j
    have v := r j
    rw [deg_add] at v
    omega
  obtain ⟨m,n,k⟩ := opened_counts a.keys
  have o : oddLen a.keys=a.cut.o := by
    simp only [keys,oddLen,total_append,Cut.o,cut,a.a.colors.2.2,a.b.colors.2.2]
  have u := z.shape.volume a.split.source
  have w := a.split.book
  have j := bill (b++opened a.keys)
  have g := bill b
  rw [←h] at j
  rw [t.pair] at u
  refine ⟨h,?_,?_,?_,?_⟩
  · simp only [xorSize,total_append,m,n,k,o,Cut.r,Short.e] at j g u ⊢
    omega
  · rw [total_append,total_append,m,o,t.odd];omega
  · rw [total_append,total_append,n,t.quad,fours];omega
  · rw [total_append,total_append,k,t.long];omega

theorem full_write {b} (f : Parts a.fixed b) (y : Completion a.cut)
    (e : Exhausted a.cut y.s) :
    ∃ z : Presented a, Ledger y (b++opened a.keys) (b++z.spectrum) := by
  obtain ⟨s,h,t⟩ := shape_of_exhausted a.split.counts y e
  obtain ⟨z,u⟩ := a.present_shape h
  rw [←u] at t
  exact ⟨z,a.ledger f z y t⟩

/-- The old transfer interface is a consequence of the edge-list model. -/
theorem represents {b} (f : Parts a.fixed b) :
    Represents a.cut (b++opened a.keys) (fun z : Presented a => b++z.spectrum) := by
  constructor
  · intro z
    obtain ⟨y,t⟩ := project_shape a.split.counts z.shape
    exact ⟨y,a.ledger f z y t⟩
  · intro y e
    exact a.full_write f y (by rw [e];exact exhausted _)

theorem compatibility :
    ∃ (initial : State) (final : Presented a → State),
      Parts (p.f.graph+p.g.graph) initial ∧
      (∀ z, Parts (full p.f p.g z.cs) (final z)) ∧
      (∀ cs, Bij p.f p.g cs → ∃ z : Presented a, z.cs=cs) ∧
      Represents a.cut initial final ∧
      (∀ y : Completion a.cut, Exhausted a.cut y.s → ∃ z, Ledger y initial (final z)) := by
  obtain ⟨b,f,_⟩ := a.split.hidden.parts
  exact ⟨_,_,a.before f,a.after f,fun _ h => a.present h,a.represents f,a.full_write f⟩
end Analysis

theorem compatibility (p : Problem) :
    let a := study p
    ∃ (initial : State) (final : Presented a → State),
      Parts (p.f.graph+p.g.graph) initial ∧
      (∀ z, Parts (full p.f p.g z.cs) (final z)) ∧
      (∀ cs, Bij p.f p.g cs → ∃ z : Presented a, z.cs=cs) ∧
      Represents a.cut initial final :=
  by
    obtain ⟨b,f,i,j,k,l,_⟩ := (study p).compatibility
    exact ⟨b,f,i,j,k,l⟩
end Bicolor.Raw
