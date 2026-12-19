import Bicolor.Odd
namespace Bicolor.Routing
open Hue
set_option maxHeartbeats 2000000

def paint (c : Bool) : Hue := if c then red else blue
def loopArc (s c : Bool) : Arc :=
  { src := some (c,s), dst := some (c,!s), hue := paint c }
def bridgeArc (s d : Bool) : Arc :=
  { src := some (d,s), dst := some (!d,!s), hue := both }
def tailArc (s c t incoming : Bool) : Arc :=
  if incoming then { src := none, dst := some (c,!s), hue := paint c, first := (c,t) }
  else { src := some (c,s), dst := none, hue := paint c, last := (c,t) }

def batch (x y : Arc) (n i : Nat) :=
  List.replicate (min i n) x ++ List.replicate (n - min i n) y

structure Site where
  r : Nat
  b : Nat
  m : Nat
  rr : Nat
  rb : Nat
  br : Nat
  bb : Nat
  deriving Repr

structure Pick where
  m : Nat
  rr : Nat
  rb : Nat
  br : Nat
  bb : Nat
  deriving Repr

namespace Site
def arcs (f : Site) (s : Bool) (d : Pick) : List Arc :=
  List.replicate f.r (loopArc s true) ++ List.replicate f.b (loopArc s false) ++
  batch (bridgeArc s true) (bridgeArc s false) f.m d.m ++
  batch (tailArc s true true true) (tailArc s true true false) f.rr d.rr ++
  batch (tailArc s true false true) (tailArc s true false false) f.rb d.rb ++
  batch (tailArc s false true true) (tailArc s false true false) f.br d.br ++
  batch (tailArc s false false true) (tailArc s false false false) f.bb d.bb

def nR (f : Site) : Int := (f.rr : Int)+f.rb
def nB (f : Site) : Int := (f.br : Int)+f.bb
def a (f : Site) : Int := (f.rr : Int)-f.rb
def b' (f : Site) : Int := (f.bb : Int)-f.br
def legal (f : Site) (d : Pick) :=
  d.m ≤ f.m ∧ d.rr ≤ f.rr ∧ d.rb ≤ f.rb ∧ d.br ≤ f.br ∧ d.bb ≤ f.bb
end Site

theorem total_append {α} (f : α → Int) (xs ys : List α) :
    total f (xs++ys) = total f xs + total f ys := by
  induction xs <;> simp [total, *,Int.add_assoc]

theorem total_rep (f : Arc → Int) (n : Nat) (x : Arc) :
    total f (List.replicate n x) = (n : Int)*f x := by
  induction n <;> simp [List.replicate_succ,total, *,Int.add_mul,Int.add_comm]

theorem total_same (f : Arc → Int) (x y : Arc) (n i : Nat) (e : f x = f y) :
    total f (batch x y n i) = (n : Int)*f x := by
  simp only [batch,total_append,total_rep,←e,←Int.add_mul]
  rw [show ((min i n : Nat) : Int) + ↑(n - min i n) = n by omega]

theorem total_pair (f : Arc → Int) (x y : Arc) (n i : Nat) (e : i ≤ n) :
    total f (batch x y n i) = (i : Int)*f x + ((n:Int)-i)*f y := by
  simp [batch,total_append,total_rep,Nat.min_eq_left e,Int.ofNat_sub e]

theorem valid_append {xs ys} : Valid (xs++ys) ↔ Valid xs ∧ Valid ys := by
  simp [Valid,List.mem_append,or_imp,forall_and]

theorem valid_rep {x : Arc} (n : Nat) (h : x.ok) : Valid (List.replicate n x) := by
  intro y hy
  have k := (List.mem_replicate.mp hy).2
  subst y
  exact h

theorem Site.valid (f : Site) (s : Bool) (d : Pick) : Valid (f.arcs s d) := by
  simp only [arcs,batch,valid_append]
  repeat' apply And.intro
  all_goals apply valid_rep
  all_goals simp [loopArc,bridgeArc,tailArc,Arc.ok,paint,Hue.has,Hue.b,Hue.r]

theorem Site.scores (f : Site) (s : Bool) (d : Pick) :
    Scores (f.arcs s d) f.a f.b' f.m := by
  have bridge (u v : Bool) : score u v (bridgeArc s true) = score u v (bridgeArc s false) := by
    cases u <;> cases v <;> rfl
  have tail (u v c t : Bool) :
      score u v (tailArc s c t true) = score u v (tailArc s c t false) := by
    simp [score,tailArc,tip,color,toll]
  unfold Scores
  simp only [arcs,total_append,total_rep,
    total_same (score _ _) _ _ _ _ (bridge _ _),
    total_same (score _ _) _ _ _ _ (tail _ _ _ _)]
  simp [loopArc,bridgeArc,tailArc,score,tip,tone,color,toll,a,b']
  all_goals omega

theorem Site.loss {f : Site} {d : Pick} (s : Bool) (h : f.legal d) :
    total wrong (f.arcs s d) = (f.rr : Int)-d.rr+d.rb+f.br-d.br+d.bb := by
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  simp only [arcs,total_append,total_rep,total_pair _ _ _ _ _ h1,total_pair _ _ _ _ _ h2,
    total_pair _ _ _ _ _ h3,total_pair _ _ _ _ _ h4,total_pair _ _ _ _ _ h5]
  simp [loopArc,bridgeArc,tailArc,wrong]
  omega

def Site.outR (f : Site) (d : Pick) : Int := (f.r:Int)+d.m+f.nR-d.rr-d.rb
def Site.inR (f : Site) (d : Pick) : Int := (f.r:Int)+f.m-d.m+d.rr+d.rb
def Site.outB (f : Site) (d : Pick) : Int := (f.b:Int)+f.m-d.m+f.nB-d.br-d.bb
def Site.inB (f : Site) (d : Pick) : Int := (f.b:Int)+d.m+d.br+d.bb

theorem Site.balance {f : Site} {d : Pick} (s : Bool) (p : Pin) (h : f.legal d) :
    total (bal p) (f.arcs s d) =
    (if p.2 = s then (if p.1 then f.outR d else f.outB d)
                  else -(if p.1 then f.inR d else f.inB d)) := by
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  simp only [arcs,total_append,total_rep,total_pair _ _ _ _ _ h1,total_pair _ _ _ _ _ h2,
    total_pair _ _ _ _ _ h3,total_pair _ _ _ _ _ h4,total_pair _ _ _ _ _ h5]
  rcases p with ⟨c,b⟩
  cases s <;> cases c <;> cases b <;>
    simp [loopArc,bridgeArc,tailArc,bal,outR,outB,inR,inB,nR,nB] <;> omega

end Bicolor.Routing
