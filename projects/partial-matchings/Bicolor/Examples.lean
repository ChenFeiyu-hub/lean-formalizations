import Bicolor.Corollaries
namespace Bicolor.Examples

/-- Resource verification by reduction only, for the three examples
    from the round-34 note. -/
def bothBridges : Face := ⟨1,1,0,0,0,0,0,0,0,0,0⟩
def first : Cut := ⟨bothBridges,bothBridges,6,rfl,rfl⟩
def alternative : Short := ⟨0,0,0,1,1,0⟩

theorem fixed_short {x : Cut} {s : Short} (f : Fits x s)
    (e : s.E x = 0) (h : s.h = x.h) :
    ∃ y : Completion x, y.s=s ∧ y.cost=x.value := by
  obtain ⟨w,u,l⟩ := Wiring.attain f
  let y : Completion x := ⟨s,f,w⟩
  exact ⟨y,rfl,y.equality.mpr ⟨e,h,u,l⟩⟩

theorem common_tie :
    first.value = 10 ∧
    ∃ v w : Completion first, v.cost=10 ∧ w.cost=10 ∧ v.s.k=1 ∧ w.s.k=0 ∧
      v.s.j=0 ∧ w.s.j=2 ∧ v.H 4=6 ∧ w.H 4=8 := by
  have h : first.value = 10 := by decide
  have f : Fits first alternative := by constructor <;> decide
  obtain ⟨v,c,_,a⟩ := canonical_minimizer first
  obtain ⟨w,s,b⟩ := fixed_short f (by decide) (by decide)
  refine ⟨h,v,w,a.trans h,b.trans h,?_⟩
  unfold Completion.H
  rw [c,s]
  decide

def second : Cut :=
  ⟨⟨0,1,0,0,0,0,0,1,0,0,1⟩,⟨1,0,0,0,0,0,0,1,0,0,1⟩,3,by decide,by decide⟩
def noShort : Short := ⟨0,0,0,0,0,0⟩

theorem short_tie :
    second.value = 9 ∧
    ∃ v w : Completion second, v.cost=9 ∧ w.cost=9 ∧ v.s.k=w.s.k ∧
      v.s.j=1 ∧ w.s.j=0 ∧ v.w.u=2 ∧ w.w.u=0 := by
  have h : second.value = 9 := by decide
  have f : Fits second noShort := by constructor <;> decide
  obtain ⟨v,c,_,a⟩ := canonical_minimizer second
  obtain ⟨w,s,b⟩ := fixed_short f (by decide) (by decide)
  have u := (v.equality.mp a).2.2.1
  have z := (w.equality.mp b).2.2.1
  refine ⟨h,v,w,a.trans h,b.trans h,?_⟩
  rw [u,z,c,s]
  decide

/-- A={34,56}, B in {{25,34},{24,35}}, C={12,35}.
    Each cut has the inventory induced by the corresponding pair. -/
def AB : Cut :=
  ⟨⟨1,0,0,0,0,0,0,0,0,0,1⟩,⟨1,0,0,0,0,0,0,0,0,1,0⟩,2,by decide,by decide⟩
def BC : Cut :=
  ⟨⟨1,0,0,0,0,0,0,0,1,0,0⟩,⟨1,0,0,0,0,0,0,1,0,0,0⟩,2,by decide,by decide⟩
def AC : Cut :=
  ⟨⟨1,0,0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,1,0,1,0⟩,4,by decide,by decide⟩

theorem triangle_fails : AB.value=3 ∧ BC.value=3 ∧ AC.value=7 ∧
    AB.value + BC.value < AC.value := by decide

def emptyFace : Face := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
def empty : Cut := ⟨emptyFace,emptyFace,0,rfl,rfl⟩
theorem empty_cut : empty.value = 0 ∧ empty.c = 0 := by decide

theorem distinct_corrections :
    first.c=1 ∧ first.value=first.B2+1 ∧ second.c=0 ∧
    deficit second.a second.b second.m=1 ∧ second.value=second.B2+1 := by decide

open Edits Edits.Part

/-- A six-cycle has a two-double-reconnection script costing 14
    quarters at λ=1/4. Extrapolating the segment would give 18. -/
theorem price_break : ∃ z, Solved z ∧ Script [C 2] z 10 8 ∧
    blend 3 (-2) 10 8 < blend 3 (-2) (phi [C 2]) (xorSize [C 2]) := by
  have h : Script [C 0] [C 0] 0 0 := .perm (.refl _)
  have t : Script [C 1] [C 0,C 0] 5 4 := .rev (.step (.merge 0 0))
  have u : Script [C 2] [C 0,C 1] 5 4 := .rev (.step (.merge 0 1))
  exact ⟨[C 0,C 0,C 0],by simp [Solved],u.seq (h.beside t),by decide⟩
end Bicolor.Examples
