import Bicolor.Concrete
import Bicolor.Accounting

namespace Bicolor
namespace Routing
set_option maxHeartbeats 1200000

theorem Glue.forget {l ts} (g : Glue l ts) :
    ∃ ys, Thread (l.map Strand.arc) ys ∧ ts.map Tour.mark=ys.map Arc.mark ∧
      total Tour.odds ts=total odd ys := by
  induction g with
  | @stop l d =>
    refine ⟨_,.stop d,by simp [List.map_map,Function.comp_def,Strand.seal],?_⟩
    clear d
    induction l <;> simp [total,Strand.seal, *]
  | link r p a b m _ ih =>
    obtain ⟨ys,t,u,v⟩ := ih
    exact ⟨ys,.join p (r.map Strand.arc) a b m t,u,v⟩

theorem Rewire.forget {l r} (w : Rewire l r) :
    Splice (l.map Tour.mark) (r.map Tour.mark) ∧ total Tour.odds r=total Tour.odds l ∧
    (l.flatMap Tour.ports).Perm (r.flatMap Tour.ports) := by
  induction w with
  | stop => exact ⟨.stop _,rfl,.refl _⟩
  | swap p cx u v k meet _ ih =>
    refine ⟨.merge (p.map _) cx meet ih.1,?_,?_⟩
    · rw [ih.2.1,total_perm _ p]
      simp [swapTour,total,Int.add_assoc]
    · refine (flat_perm _ p).trans (List.Perm.trans ?_ ih.2.2)
      simp only [List.flatMap_cons,←List.append_assoc]
      exact (cross_perm u v k).append_right _

/-- Exact cover of all labelled residual ports by same-color F-G bonds. -/
def Paired (xs : List Arc) (ts : List Tour) : Prop :=
  (supply xs).Perm (ts.flatMap Tour.ports) ∧ (ts.flatMap Tour.ports).Nodup

theorem paired {xs : List Arc} (phys : ∀ a ∈ xs, Phys a)
    {ts r} (g : Glue (labelAll xs) ts) (w : Rewire ts r) : Paired xs r := by
  have pe := (g.safe (label_live phys)).1.trans w.forget.2.2
  exact ⟨pe,pe.nodup (supply_unique xs 0).1⟩

end Routing
open Routing

theorem Short.phys (s : Short) (x : Cut) (d e : Pick) :
    ∀ a ∈ s.pool x d e, Phys a := by
  intro a ha
  rcases List.mem_append.mp ha with u|u
  · exact Site.phys _ _ _ _ u
  · exact Site.phys _ _ _ _ u

/-- A concrete derivation starts from the chosen disjoint short shapes
    and the numbered occurrences of the residual stock. It does not
    take a compressed wiring or a price bound as input. -/
structure Named (x : Cut) where
  s : Short
  fits : Fits x s
  d : Pick
  e : Pick
  initial : List Tour
  final : List Tour
  glue : Glue (labelAll (s.pool x d e)) initial
  exchange : Rewire initial final

namespace Named
variable {x : Cut} (z : Named x)
def u := total Tour.odds z.final
def L := Routing.cost (z.final.map Tour.mark)
def price := x.D0+(3*(x.r+2*z.s.e x)-x.o+z.u)/2+z.L-z.s.h-z.s.j-z.s.p

theorem exact_cover : Paired (z.s.pool x z.d z.e) z.final :=
  paired (Short.phys _ _ _ _) z.glue z.exchange

theorem compress :
    ∃ y : Completion x, y.s=z.s ∧ y.w.u=z.u ∧ y.w.L=z.L ∧ y.cost=z.price := by
  obtain ⟨ys,t,m,o⟩ := z.glue.forget
  rw [label_shapes] at t
  obtain ⟨k,l,_⟩ := z.exchange.forget
  rw [m] at k
  let y : Completion x := ⟨z.s,z.fits,⟨z.d,z.e,ys,_,t,k⟩⟩
  have eq : y.w.u=z.u := (l.trans o).symm
  refine ⟨y,rfl,eq,rfl,?_⟩
  unfold Completion.cost
  rw [eq]
  rfl

theorem lift (y : Completion x) :
    ∃ z : Named x, z.s=y.s ∧ z.u=y.w.u ∧ z.L=y.w.L ∧ z.price=y.cost := by
  obtain ⟨ts,g,m,o⟩ := y.w.joined.lift _ (label_shapes _ 0)
  have v := (g.safe (label_live (Short.phys _ _ _ _))).2
  obtain ⟨r,p,e,q,_⟩ := y.w.spliced.lift ts m v
  let z : Named x := ⟨y.s,y.fits,y.w.d,y.w.e,ts,r,g,p⟩
  have eq : z.u=y.w.u := q.trans o
  have h : z.L=y.w.L := congrArg Routing.cost e
  refine ⟨z,rfl,eq,h,?_⟩
  unfold price
  rw [eq,h]
  rfl

theorem lower : x.value ≤ z.price := by
  obtain ⟨y,_,_,_,h⟩ := z.compress
  exact h ▸ y.lower

theorem gap :
    z.price-x.value = z.s.E x+(x.h-z.s.h)+(z.u-q x.a x.b (z.s.M x))/2+(z.L-z.s.C x) := by
  obtain ⟨y,h,l,r,t⟩ := z.compress
  have g := y.exact_gap
  unfold Completion.gap Completion.oddExtra Completion.cycleExtra at g
  rw [t,l,r,h] at g
  exact g

theorem equality :
    z.price = x.value ↔ z.s.E x = 0 ∧ z.s.h = x.h ∧
    z.u = q x.a x.b (z.s.M x) ∧ z.L = z.s.C x := by
  obtain ⟨y,h,l,r,t⟩ := z.compress
  have g := y.equality
  rw [t,l,r,h] at g
  exact g
end Named

theorem named_minimizer (x : Cut) :
    ∃ z : Named x, z.s=canonical x ∧ Exhausted x z.s ∧
      Paired (z.s.pool x z.d z.e) z.final ∧ z.price=x.value := by
  obtain ⟨y,c,e,h⟩ := canonical_minimizer x
  obtain ⟨z,a,_,_,b⟩ := Named.lift y
  exact ⟨z,a.trans c,by rw [a]; exact e,z.exact_cover,b.trans h⟩

theorem named_bicolor (x : Cut) :
    Minimum (fun _ : Named x => True) Named.price (x.D0+x.r-x.h+A x.a x.b x.m+x.c) := by
  obtain ⟨z,_,_,_,h⟩ := named_minimizer x
  exact ⟨fun t _ => t.lower,z,trivial,h⟩

theorem named_B2 (x : Cut) :
    Minimum (fun _ : Named x => True) Named.price
      (x.B2+x.c+deficit x.a x.b x.m) := by
  rw [←x.two_corrections x.m0]
  exact named_bicolor x
end Bicolor
