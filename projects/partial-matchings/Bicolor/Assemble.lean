import Bicolor.Stock
import Bicolor.Support

namespace Bicolor
open Routing
set_option maxHeartbeats 1500000

namespace Short
variable (s : Short) (x : Cut)
def left : Site :=
  ⟨(s.Rf x).toNat,(s.Lf x).toNat,(s.Bf x).toNat,x.f.rr,x.f.rb,x.f.br,x.f.bb⟩
def right : Site :=
  ⟨(s.Rg x).toNat,(s.Lg x).toNat,(s.Bg x).toNat,x.g.rr,x.g.rb,x.g.br,x.g.bb⟩
def pool (d e : Pick) := (s.left x).arcs true d ++ (s.right x).arcs false e
end Short

variable {x : Cut} {s : Short}
namespace Fits

theorem counts (f : Fits x s) :
    ((s.left x).m : Int)+(s.right x).m = s.M x ∧
    ((s.left x).r : Int)+(s.right x).r = s.I x ∧
    ((s.left x).b : Int)+(s.right x).b = s.J x ∧
    (s.left x).nR+(s.right x).nR = x.nR ∧
    (s.left x).nB+(s.right x).nB = x.nB ∧
    (s.left x).a+(s.right x).a = x.a ∧ (s.left x).b'+(s.right x).b' = x.b := by
  have h := f.stocks
  simp only [Short.left,Short.right,Short.M,Short.I,Short.J,Short.Bf,Short.Bg,
    Short.Rf,Short.Rg,Short.Lf,Short.Lg,Site.nR,Site.nB,Site.a,Site.b',Cut.a,Cut.b,
    Cut.nR,Cut.nB,Cut.R,Cut.S,Cut.T,Cut.U] at *
  omega

theorem scores (f : Fits x s) (d e : Pick) :
    Scores (s.pool x d e) x.a x.b (s.M x) := by
  have h := f.counts
  have a := (s.left x).scores true d
  have b := (s.right x).scores false e
  unfold Scores at *
  simp only [Short.pool,total_append]
  omega

theorem need (f : Fits x s) (d e : Pick) :
    Needs ((s.pool x d e).map Arc.mark) = s.C x := by
  change (feet (_ ++ _)).need = _
  obtain ⟨hm,hi,hj,hn,hr,_⟩ := f.counts
  rw [feet_both,hm,hi,hj,hn,hr]
  have b := f.bounds
  exact need_summary _ _ _ _ _ b.bm (by have := b.ar; have := b.ra; omega)
    (by have := b.bb; have := b.rb; omega)

theorem sides (f : Fits x s) :
    2*((s.left x).r : Int)+(s.left x).m+(s.left x).nR =
      2*((s.right x).r : Int)+(s.right x).m+(s.right x).nR ∧
    2*((s.left x).b : Int)+(s.left x).m+(s.left x).nB =
      2*((s.right x).b : Int)+(s.right x).m+(s.right x).nB := by
  have h := f.stocks
  have u := x.red
  have v := x.blue
  simp only [Short.left,Short.right,Short.Bf,Short.Bg,Short.Rf,Short.Rg,Short.Lf,
    Short.Lg,Site.nR,Site.nB,Face.reds,Face.blues] at *
  omega

theorem balanced (f : Fits x s) {d e : Pick} (hd : (s.left x).legal d)
    (he : (s.right x).legal e) (t : Int)
    (w : 2*((d.m:Int)+e.m)-s.M x = t)
    (r : 2*((d.rr:Int)+e.rr+d.rb+e.rb)-x.nR = t)
    (b : 2*((d.br:Int)+e.br+d.bb+e.bb)-x.nB = -t) :
    Balanced (s.pool x d e) := by
  have h := f.counts
  have z := f.sides
  intro p
  rw [Short.pool,total_append,Site.balance _ _ hd,Site.balance _ _ he]
  rcases p with ⟨c,l⟩
  cases c <;> cases l <;> simp [Site.inR,Site.outR,Site.inB,Site.outB] <;> omega

theorem splitStock (i j : Nat) (t : Int) (lo : 0 ≤ t) (hi : t ≤ (i:Int)+j) :
    ∃ a b : Nat, a ≤ i ∧ b ≤ j ∧ (a:Int)+b = t := by
  exact ⟨min i t.toNat,t.toNat-min i t.toNat,by omega⟩

theorem selections (f : Fits x s) :
    ∃ d e, (s.left x).legal d ∧ (s.right x).legal e ∧
      Balanced (s.pool x d e) ∧ total wrong (s.pool x d e) = q x.a x.b (s.M x) := by
  obtain ⟨t,ht,loss,_⟩ := optimum_flow f.bounds
  obtain ⟨i,j,h1,h2,h3,h4⟩ := bridge_orientation ht
  obtain ⟨hr,hs,hu,hv⟩ := x.tails
  have nt := ht.parity
  have nr := f.bounds.pr
  have nb := f.bounds.ps
  obtain ⟨rr,rb,z1,z2,z3,z4,r,wR⟩ := terminal_orientation x.R x.S t hr hs
    ht.rlo ht.rhi (nt.trans nr.symm)
  obtain ⟨br,bb,u1,u2,u3,u4,b,wB⟩ := terminal_orientation x.T x.U (-t) hu hv
    (by change -x.nB ≤ -t; have := ht.bhi; omega)
    (by change -t ≤ x.nB; have := ht.blo; omega)
    (by change (-t)%2 = x.nB%2; omega)
  obtain ⟨fm,gm,m1,m2,mt⟩ := splitStock (s.left x).m (s.right x).m i h1
    (by rw [f.counts.1]; omega)
  obtain ⟨fr,gr,r1,r2,rt⟩ := splitStock x.f.rr x.g.rr rr z1 z2
  obtain ⟨fs,gs,s1,s2,st⟩ := splitStock x.f.rb x.g.rb rb z3 z4
  obtain ⟨fu,gu,t1,t2,ut⟩ := splitStock x.f.br x.g.br br u1 u2
  obtain ⟨fv,gv,v1,v2,vt⟩ := splitStock x.f.bb x.g.bb bb u3 u4
  let d : Pick := ⟨fm,fr,fs,fu,fv⟩
  let e : Pick := ⟨gm,gr,gs,gu,gv⟩
  have hd : (s.left x).legal d := ⟨m1,r1,s1,t1,v1⟩
  have he : (s.right x).legal e := ⟨m2,r2,s2,t2,v2⟩
  refine ⟨d,e,hd,he,f.balanced hd he t ?_ ?_ ?_,?_⟩
  · simp only [d,e]; omega
  · simp only [d,e,Cut.nR]; omega
  · simp only [d,e,Cut.nB]; omega
  · rw [Short.pool,total_append,Site.loss _ hd,Site.loss _ he]
    unfold mismatch at loss
    rw [show x.T-x.U- -t = -(x.b-t) by unfold Cut.b; omega,
        show mag (-(x.b-t)) = mag (x.b-t) by unfold mag; omega] at wB
    change 2*(x.R-rr+rb) = mag (x.a-t) at wR
    simp only [d,e,Short.left,Short.right]
    unfold Cut.R at wR
    unfold Cut.T at wB
    omega
end Fits

/-- A residual wiring is a full assignment of directions, joins and
    optional circuit exchanges. Cost counts *actual* equal-colored paths. -/
structure Wiring (x : Cut) (s : Short) where
  d : Pick
  e : Pick
  walks : List Arc
  final : List Mark
  joined : Thread (s.pool x d e) walks
  spliced : Splice (walks.map Arc.mark) final

namespace Wiring
variable (w : Wiring x s)
def u := total odd w.walks
def L := cost w.final

theorem lower (f : Fits x s) (w : Wiring x s) :
    q x.a x.b (s.M x) ≤ w.u ∧ (w.u-q x.a x.b (s.M x))%2 = 0 ∧ s.C x ≤ w.L := by
  have h := f.bounds
  have e := w.joined.odd_lower (f.scores w.d w.e) h.bm h.pa h.pb
  refine ⟨e.1,e.2,?_⟩
  rw [←f.need w.d w.e,w.joined.needs,(splice_invariant w.spliced).1]
  exact (circle_minimum _).1

theorem attain (f : Fits x s) :
    ∃ w : Wiring x s, w.u = q x.a x.b (s.M x) ∧ w.L = s.C x := by
  obtain ⟨d,e,_,_,b,l⟩ := f.selections
  obtain ⟨ys,h⟩ := can_thread _ (valid_append.mpr ⟨Site.valid _ _ _,Site.valid _ _ _⟩) b
  obtain ⟨zs,k,p⟩ := (circle_minimum (ys.map Arc.mark)).2
  let w : Wiring x s := ⟨d,e,ys,zs,h,k⟩
  have u := (lower f w).1
  have v : w.u ≤ q x.a x.b (s.M x) := l ▸ h.odd_le
  refine ⟨w,by omega,?_⟩
  change cost zs = _
  rw [p,←h.needs]
  exact f.need d e
end Wiring
end Bicolor
