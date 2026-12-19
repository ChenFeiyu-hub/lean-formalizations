import Bicolor.Ports
import Bicolor.Examples
namespace Bicolor
open Edits

/-! Interface to a separate graph representation.
    Neither implication below is a postulate. The two census conditions
    are explicit hypotheses of the transfer theorem. -/
structure Represents {α : Type} (x : Cut) (before : State) (after : α → State) : Prop where
  read : ∀ a, ∃ y : Completion x, Ledger y before (after a)
  write : ∀ y : Completion x, y.s = canonical x → ∃ a, Ledger y before (after a)

def Runs {α : Type} (after : α → State) (d h : Int) :=
  ∃ a z, Script (after a) z d h ∧ Solved z

namespace Represents
variable {α : Type} {x : Cut} {before : State} {after : α → State}
theorem exact (r : Represents x before after) :
    (∀ d h, Runs after d h → x.value ≤ d ∧ xorSize before+x.r ≤ h) ∧
    Runs after x.value (xorSize before+x.r) := by
  constructor
  · rintro d h ⟨a,z,s,t⟩
    obtain ⟨y,l⟩ := r.read a
    have h := l.script_gap s t
    exact ⟨h.1,h.2.1⟩
  · obtain ⟨y,c,_,h⟩ := canonical_minimizer x
    obtain ⟨a,l⟩ := r.write y c
    obtain ⟨z,g,t⟩ := l.shortest.2
    have u : y.s.e x = 0 := by simp [Short.e,c,canonical]
    rw [h,u,Int.mul_zero,Int.add_zero] at g
    exact ⟨a,z,g,t⟩

theorem prices (r : Represents x before after) (i j : Int)
    (_j0 : 0 < j) (lo : j≤2*i) (hi : i≤j) :
    Minimum (fun p : Int × Int => Runs after p.1 p.2)
      (fun p => blend (j-i) (2*i-j) p.1 p.2)
      (blend (j-i) (2*i-j) x.value (xorSize before+x.r)) := by
  refine ⟨?_,(x.value,xorSize before+x.r),r.exact.2,rfl⟩
  intro p h
  have a := r.exact.1 _ _ h
  exact blend_mono (by omega) (by omega) a.1 a.2
end Represents

namespace Routing

theorem Thread.limits {xs ys} (p : Thread xs ys) :
    ys.length ≤ xs.length ∧ (ys.length=xs.length → Done xs) := by
  induction p with
  | stop d => exact ⟨Nat.le_refl _,fun _ => d⟩
  | join _ pe _ _ _ _ ih =>
    have := pe.length_eq
    simp only [List.length_cons] at ih this
    omega

theorem two_arcs {xs ys} (p : Thread xs ys) (n : xs.length=2) (o : ¬Done xs) :
    cost (ys.map Arc.mark) ≤ 1 := by
  have h := p.limits
  have d := mt h.2 o
  have b : ys.length < 2 := by omega
  match ys with
  | [] => decide
  | [a] => simp [cost]; split <;> omega
  | a::b'::l => simp at b; omega
end Routing

namespace Examples
open Part

/-- The four cells of the common-edge counterexample, given by their
    alternating component spectra. C k has 2*(k+1) edges. -/
def table (p : Bool × Bool) : State :=
  match p with
  | (true,true) => [C 0,C 2]
  | (false,false) => [C 1,C 1]
  | _ => [C 3]
def base : State := [P 2,P 2]

theorem table_repr : Represents first base table := by
  constructor
  · rintro ⟨a,b⟩
    have make (s : Short) (f : Fits first s) :
        ∃ y : Completion first, y.s=s ∧ y.w.u=q first.a first.b (s.M first) ∧
          y.w.L=s.C first := by
      obtain ⟨w,u,l⟩ := Wiring.attain f
      exact ⟨⟨s,f,w⟩,rfl,u,l⟩
    cases a <;> cases b
    · obtain ⟨y,t,u,l⟩ := make alternative (by constructor <;> decide)
      refine ⟨y,?_⟩
      constructor <;> try simp only [u,l,t]
      all_goals decide
    · obtain ⟨y,t,u,l⟩ := make noShort (by constructor <;> decide)
      refine ⟨y,?_⟩
      constructor <;> try simp only [u,l,t]
      all_goals decide
    · obtain ⟨y,t,u,l⟩ := make noShort (by constructor <;> decide)
      refine ⟨y,?_⟩
      constructor <;> try simp only [u,l,t]
      all_goals decide
    · obtain ⟨y,t,u,l⟩ := make _ (canonical_fits first)
      refine ⟨y,?_⟩
      constructor <;> try simp only [u,l,t]
      all_goals decide
  · rintro ⟨s,f,w⟩ c
    change s=canonical first at c
    subst s
    have pool : (canonical first).pool first w.d w.e =
        [Routing.bridgeArc true (0<w.d.m),Routing.bridgeArc false (0<w.e.m)] := by
      let site : Routing.Site := ⟨0,0,1,0,0,0,0⟩
      change site.arcs true w.d ++ site.arcs false w.e = _
      have eq (s : Bool) (p : Routing.Pick) :
          site.arcs s p=[Routing.bridgeArc s (0<p.m)] := by
        by_cases h : 0<p.m
        · simp [site,Routing.Site.arcs,Routing.batch,h,Nat.min_eq_right (show 1≤p.m by omega)]
        · simp [site,Routing.Site.arcs,Routing.batch,show p.m=0 by omega]
      rw [eq,eq]
      rfl
    have u : w.u=0 := by
      have z : Routing.total Routing.wrong ((canonical first).pool first w.d w.e) = 0 := by
        rw [pool]
        rfl
      have a := w.joined.odd_le
      have b := (Wiring.lower f w).1
      have k : q first.a first.b ((canonical first).M first) = 0 := by decide
      change w.u ≤ _ at a
      omega
    have low := (Wiring.lower f w).2.2
    have one : (canonical first).C first=1 := by decide
    have upper : w.L ≤ 1 := by
      have j := w.joined
      have n : ((canonical first).pool first w.d w.e).length=2 := by
        rw [pool]
        rfl
      have a := (Routing.splice_invariant w.spliced).2
      apply Int.le_trans a
      have open2 : ¬Routing.Done ((canonical first).pool first w.d w.e) := by
        rw [pool]
        intro f
        have z := f _ (.head _)
        simp [Routing.bridgeArc] at z
      exact Routing.two_arcs j n open2
    refine ⟨(true,true),?_⟩
    have l : w.L=1 := by omega
    constructor <;> try simp only [u,l]
    all_goals decide
theorem table_closed_form :
    (∀ d h, Runs table d h → 10 ≤ d ∧ 6 ≤ h) ∧ Runs table 10 6 :=
  table_repr.exact

theorem four_cells :
    phi (table (true,true)) = 10 ∧ phi (table (true,false)) = 13 ∧
    phi (table (false,true)) = 13 ∧ phi (table (false,false)) = 10 := by decide

end Examples
end Bicolor
