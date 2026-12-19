import Bicolor.Extract
namespace Bicolor.Raw
open Routing
set_option maxHeartbeats 1400000

theorem cancel_right {a b c : G} (p : b+a=c+a) : b=c :=
  cancel ((gc _ _).trans (p.trans (gc _ _)))

structure Sheet (f : Input) (s : Bool) where
  fee0 : Int
  result : F f.graph fee0
  pieces : Extract s f.selected f.graph fee0

theorem sheet_exists (f : Input) (s : Bool) : Nonempty (Sheet f s) := by
  obtain ⟨i,p⟩ := f.decompose
  obtain ⟨e⟩ := Extract.exists_of s f.selected p
  exact ⟨⟨i,p,e⟩⟩

namespace Sheet
variable {f : Input} {s : Bool} (a : Sheet f s)
theorem slots : a.pieces.active.ports s=holes f.boundary :=
  a.pieces.select.trans f.masked
theorem core : f.core=a.pieces.fixed+a.pieces.active.body := by
  apply cancel_right (a:=holes f.boundary)
  exact f.parts.symm.trans (a.pieces.reconstruct.trans (by rw [a.slots]))
theorem sizes (c : Bool) : countNames c f.boundary=countPorts c a.pieces.keys := by
  have p : f.boundary.Perm a.pieces.names := by
    apply List.perm_iff_count.mpr
    intro x
    rw [←holes_row,←holes_row,←a.slots,a.pieces.ports]
  exact (total_perm _ p).trans (a.pieces.count c)
theorem colors :
    (sideFace a.pieces.keys s).reds=countNames true f.boundary ∧
    (sideFace a.pieces.keys s).blues=countNames false f.boundary ∧
    (sideFace a.pieces.keys s).odd=oddLen a.pieces.keys := by
  rw [a.sizes,a.sizes]
  exact census _ _ a.pieces.sides
end Sheet

/-- These are the raw input hypotheses. Separate enforces one copy
    of each vertex, across both faces and within either face. -/
structure Problem where
  f : Input
  g : Input
  distinct : Separate f g
  balanced : ∀ c,countNames c f.boundary=countNames c g.boundary

structure Analysis (p : Problem) where
  a : Sheet p.f true
  b : Sheet p.g false

theorem analyze (p : Problem) : Nonempty (Analysis p) := by
  obtain ⟨a⟩ := sheet_exists p.f true
  obtain ⟨b⟩ := sheet_exists p.g false
  exact ⟨⟨a,b⟩⟩

/-- No cost minimization occurs in the choice of a decomposition. -/
noncomputable def study (p : Problem) : Analysis p := Classical.choice (analyze p)

namespace Analysis
variable {p : Problem} (a : Analysis p)
def cut : Cut :=
  ⟨sideFace a.a.pieces.keys true,sideFace a.b.pieces.keys false,a.a.fee0+a.b.fee0,
   a.a.colors.1.trans ((p.balanced _).trans a.b.colors.1.symm),
   a.a.colors.2.1.trans ((p.balanced _).trans a.b.colors.2.1.symm)⟩
noncomputable def data := a.a.pieces.active+a.b.pieces.active
noncomputable def fixed := a.a.pieces.fixed+a.b.pieces.fixed
def keys := a.a.pieces.keys++a.b.pieces.keys
def paid := a.a.pieces.paid+a.b.pieces.paid

theorem internal :
    Minimum (Finishes p.f.graph) id a.a.fee0 ∧ Minimum (Finishes p.g.graph) id a.b.fee0 := by
  have s := p.distinct
  constructor
  · apply a.a.result.distance
    intro x
    have v := s x
    rw [p.f.degree];simp only [deg_add] at v;omega
  · apply a.b.result.distance
    intro x
    have v := s x
    rw [p.g.degree];simp only [deg_add] at v;omega

theorem split : Split a.cut a.keys a.data a.fixed a.paid := by
  constructor
  · exact a.a.pieces.source.add a.b.pieces.source
  · unfold From keys cut
    constructor
    · symm;apply side_union;intro k t;rw [a.b.pieces.sides k t];decide
    · symm;rw [side_perm List.perm_append_comm]
      apply side_union;intro k t;rw [a.a.pieces.sides k t];decide
  · exact a.a.pieces.frozen.plus a.b.pieces.frozen
  · have h := a.a.pieces.amount
    have z := a.b.pieces.amount
    have v := census _ _ a.a.pieces.sides
    have w := census _ _ a.b.pieces.sides
    simp only [cut,paid,data,Cut.o,dw,weight,if_true,if_false,Bool.false_eq_true] at *
    omega

theorem left : a.data.ports true=holes p.f.boundary := by
  have z : a.b.pieces.active.ports true=0 := a.b.pieces.noneOther
  rw [data,dp,z,add0,a.a.slots]
theorem right : a.data.ports false=holes p.g.boundary := by
  have z : a.a.pieces.active.ports false=0 := a.a.pieces.noneOther
  rw [data,dp,z,zeroAdd,a.b.slots]

theorem agreement {e cs} (h : D.body e=a.data.body+bonds cs) :
    a.fixed+e.body=full p.f p.g cs := by
  rw [h,full,a.a.core,a.b.core,fixed,data,db]
  ac_rfl

/-- Every raw double bijection is read at its true shortest edit price. -/
theorem read {cs} (h : Bij p.f p.g cs) :
    ∃ y : Completion a.cut, F (full p.f p.g cs) y.cost := by
  obtain ⟨e,w,k,b⟩ := Sew.ofBonds cs a.data
    (a.left.trans (hole_perm h.1).symm) (a.right.trans (hole_perm h.2).symm)
  obtain ⟨y,t⟩ := a.split.read w k
  exact ⟨y,t.move (a.agreement b) rfl⟩

/-- Every compressed derivation expands to an actual double bijection.
    An omitted short tariff can only decrease the physical cost. -/
theorem write (y : Completion a.cut) :
    ∃ cs j, Bij p.f p.g cs ∧ F (full p.f p.g cs) j ∧ j≤y.cost := by
  obtain ⟨e,j,w,z,t,q⟩ := a.split.write y
  obtain ⟨cs,v,b⟩ := w.out z a.left a.right
  exact ⟨cs,j,v,t.move (a.agreement b) rfl,q⟩

theorem lower {cs i} (h : Bij p.f p.g cs) (r : Finishes (full p.f p.g cs) i) :
    a.cut.value ≤ i := by
  obtain ⟨y,f⟩ := a.read h
  exact Int.le_trans y.lower ((f.distance (h.simple p.distinct)).1 i r)

theorem optimal :
    ∃ cs, Bij p.f p.g cs ∧ Minimum (Finishes (full p.f p.g cs)) id a.cut.value := by
  obtain ⟨y,_,_,e⟩ := canonical_minimizer a.cut
  obtain ⟨cs,j,h,f,q⟩ := a.write y
  have z := a.lower h f.pay
  have k : j=a.cut.value := by omega
  exact ⟨cs,h,(f.move rfl k).distance (h.simple p.distinct)⟩
end Analysis

def Allows (p : Problem) (i : Int) :=
  ∃ cs, Bij p.f p.g cs ∧ Finishes (full p.f p.g cs) i

/-- Endpoint minimum for *any* decomposition of the original edge lists. -/
theorem raw_minimum {p : Problem} (a : Analysis p) : Minimum (Allows p) id a.cut.value := by
  obtain ⟨cs,h,k⟩ := a.optimal
  obtain ⟨i,u,rfl⟩ := k.2
  exact ⟨fun _ ⟨_,h,r⟩ => a.lower h r,_,⟨cs,h,u⟩,rfl⟩

theorem independent {p : Problem} (a b : Analysis p) : a.cut.value=b.cut.value := by
  have u := raw_minimum a
  have v := raw_minimum b
  obtain ⟨i,r,k⟩ := u.2
  obtain ⟨j,s,l⟩ := v.2
  have := u.1 j s
  have := v.1 i r
  omega

theorem endpoint_bicolor (p : Problem) :
    let x := (study p).cut
    Minimum (Allows p) id (x.D0+x.r-x.h+A x.a x.b x.m+x.c) :=
  raw_minimum _

theorem endpoint_B2 (p : Problem) :
    let x := (study p).cut
    Minimum (Allows p) id (x.B2+x.c+deficit x.a x.b x.m) := by
  dsimp only
  rw [←Cut.two_corrections _ (Cut.m0 _)]
  exact raw_minimum _
end Bicolor.Raw
