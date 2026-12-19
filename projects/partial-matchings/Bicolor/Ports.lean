import Bicolor.Named

namespace Bicolor
open Routing
set_option maxHeartbeats 1300000

/-- The index of a short shape is a separate label namespace.
    A zero bridge may have two ports at the same endpoint; the colors
    are then distinct. -/
inductive Coupon where
  | common | redUnit | blueUnit | fTwo | gTwo | four
  deriving DecidableEq, Repr

namespace Coupon
def bonds : Coupon → List Bond
  | common => [⟨true,0,0⟩,⟨false,0,0⟩]
  | redUnit => [⟨true,0,0⟩,⟨true,1,1⟩]
  | blueUnit => [⟨false,0,0⟩,⟨false,1,1⟩]
  | fTwo => [⟨true,0,0⟩,⟨false,1,0⟩]
  | gTwo => [⟨true,0,0⟩,⟨false,0,1⟩]
  | four => [⟨true,0,0⟩,⟨true,1,1⟩,⟨false,0,1⟩,⟨false,1,0⟩]
def ports (c : Coupon) := c.bonds.flatMap Bond.ends
theorem unique (c : Coupon) : c.ports.Nodup := by cases c <;> decide
end Coupon

def Short.coupons (s : Short) :=
  List.replicate s.k.toNat Coupon.common ++
  List.replicate s.hr.toNat Coupon.redUnit ++ List.replicate s.hb.toNat Coupon.blueUnit ++
  List.replicate s.f2.toNat Coupon.fTwo ++ List.replicate s.g2.toNat Coupon.gTwo ++
  List.replicate s.p.toNat Coupon.four

def hit (c side : Bool) (p : Port) : Int := if p.color=c ∧ p.side=side then 1 else 0
def meter (c side : Bool) (a : Arc) : Int :=
  total (hit c side) (label a 0).ports

theorem zero_label (c side : Bool) (a : Arc) (i : Nat) :
    total (hit c side) (label a i).ports = meter c side a := by
  cases h : a.src <;> cases k : a.dst <;>
    simp [meter,label,Strand.ports,exposed,h,k,total,hit]

theorem supply_total (c side : Bool) (xs : List Arc) (i : Nat) :
    total (hit c side) (supply xs i) = total (meter c side) xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [show supply (x::xs) i = (label x i).ports++supply xs (i+1) from by
      simp [supply,labelAll,List.zipIdx_cons],total_append,zero_label,ih,total]

theorem site_total (f : Site) (s c side : Bool) (d : Pick) :
    total (meter c side) (f.arcs s d) =
      if s=side then
        (if c then 2*(f.r:Int)+f.m+f.nR else 2*(f.b:Int)+f.m+f.nB) else 0 := by
  have bridge : meter c side (bridgeArc s true) = meter c side (bridgeArc s false) := by
    simp [meter,label,Strand.ports,bridgeArc,exposed,total,hit,Int.add_comm]
  have tail (u v : Bool) :
      meter c side (tailArc s u v true) = meter c side (tailArc s u v false) := by
    simp [meter,label,Strand.ports,tailArc,exposed,total,hit]
  simp only [Site.arcs,total_append,total_rep,total_same _ _ _ _ _ bridge,
    total_same _ _ _ _ _ (tail _ _)]
  cases s <;> cases c <;> cases side <;>
    simp [meter,label,Strand.ports,bridgeArc,loopArc,tailArc,exposed,total,hit,
      Site.nR,Site.nB] <;> omega

def portion (c side : Bool) (a : Coupon) := total (hit c side) a.ports
theorem portion_rep (f : Coupon → Int) (n : Nat) (x : Coupon) :
    total f (List.replicate n x) = (n : Int)*f x := by
  induction n <;> simp [List.replicate_succ,total, *,Int.add_mul,Int.add_comm]

theorem coupon_total {x : Cut} {s : Short} (f : Fits x s) (c side : Bool) :
    total (portion c side) s.coupons = s.k+s.j+2*s.p+2*(if c then s.hr else s.hb) := by
  have k := f.k0
  have h := f.r0
  have g := f.b0
  have u := f.f0
  have v := f.g0
  have w := f.p0
  simp only [Short.coupons,total_append,portion_rep]
  cases c <;> cases side <;>
    simp [portion,Coupon.ports,Coupon.bonds,Bond.ends,total,hit,Short.j] <;> omega

theorem Named.all_ports {x : Cut} (z : Named x) (c side : Bool) :
    total (portion c side) z.s.coupons +
      total (hit c side) (z.final.flatMap Tour.ports) =
        if c then x.f.reds else x.f.blues := by
  have a := z.fits.stocks
  have r := x.red
  have b := x.blue
  rw [coupon_total z.fits,←total_perm _ z.exact_cover.1,supply_total,Short.pool,
    total_append,site_total,site_total]
  cases c <;> cases side <;>
    simp only [Short.left,Short.right,Short.Bf,Short.Bg,Short.Rf,Short.Rg,Short.Lf,
    Short.Lg,Site.nR,Site.nB,Face.reds,Face.blues,if_true,if_false,Bool.false_eq_true,
    Bool.true_eq_false] at * <;> omega
end Bicolor
