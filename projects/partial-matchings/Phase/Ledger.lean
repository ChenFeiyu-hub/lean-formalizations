import Phase.CensusMarks

/-! The four statistics determine the actual coupon frequencies in a listed layer. After the coupons have been removed no further short circuit can be hidden. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

def ledgerOK (t : Nat → Tile) (l : List Nat) (cs : List Coupon) (i j : Int) (p : Contact) :=
  Fit t l p ∧ Scheme t p l (shortList cs+Score.rest i j) ∧ census t p l cs

def paid (t : Nat → Tile) (l : List Nat) (u : Score) (p : Contact) :=
  Fit t l p ∧ Scheme t p l u

variable {d v₀ : List Tile} {e : evenSides d} {z₀ : Short}

theorem observed (r : regular d) (a : (l.map t).Perm d) (o : Listed (inspect d e) z₀)
    (h : paid t l ((inspect d e).result z₀) p) : census t p l z₀.coupons := by
  obtain ⟨w,g⟩ := h
  obtain ⟨c,k,i,j,v,f,b,y⟩ := g.census_all w w.nd (fun _ u => u) (fun _ u => r _ (a.mem_iff.mp u))
  have u := a.symm.trans v
  obtain ⟨n,q,d⟩ := after_pick e u
  have t := f.lower_odd n
  have z := f.optimize_circles.1
  rw [q] at t;rw [d] at z
  have price := o.charge
  rw [b,shortList] at price
  obtain ⟨h,_,_⟩ := ((available e u).lower t z).2 price
  have g : z₀=Raw.tally c := by
    have A := congrArg Score.k b
    have B := congrArg Score.v b
    simp [Book.result,namedShort,shortList,Score.short,Score.rest] at A B
    exact o.unique h A B
  have no := (Selection.listed h).1
  simp [Raw.tally] at no
  have k := tally_equiv (c:=c) (u:=z₀.coupons) (g.symm.trans (will_fit o.resources.1).symm)
  exact fun a b => (y (List.count_eq_zero.mp (by omega)) a b).trans (k.count_eq a)

theorem ledger_iff (r : regular d) (a : (l.map t).Perm d) (o : Listed (inspect d e) z₀) :
    paid t l ((inspect d e).result z₀) p ↔
      ledgerOK t l z₀.coupons ((inspect d e).Q z₀) ((inspect d e).C z₀) p := by
  unfold ledgerOK shortList
  rw [will_fit o.resources.1]
  exact ⟨fun h => ⟨h.1,h.2,observed r a o h⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem actual_rest (r : regular d) (a : (l.map t).Perm v₀)
    (u : d.Perm (takeOut cs++v₀)) (o : Listed (inspect d e) (Raw.tally cs))
    (w : Fit t l p) (g : Scheme t p l v) (y : v.u=oddMin v₀) (z : rings v=closedCount v₀) :
    v=Score.rest (oddMin v₀) (closedCount v₀) := by
  have k := Trace.perm u.symm ((trace_shorts cs).add ((g.trace w).perm a))
  have low := (k.clean_bound e r).1
  obtain ⟨_,m,n⟩ := after_pick e u
  have f := o.charge
  unfold Book.result at f
  rw [←m,←n,Score.add,←y,←z] at f
  have p₀ : (Score.rest v.u (rings v)).charge=v.u+2*rings v := by simp [Score.charge,Score.rest]
  rw [p₀] at f
  rw [shortList,Score.add] at low
  have b := g.bounds.2.2.2.2.2
  rw [←y,←z]
  exact b.2 (by omega)

theorem empty_ledger (r : regular d) (a : (l.map t).Perm v₀)
    (u : d.Perm (takeOut cs++v₀)) (o : Listed (inspect d e) (Raw.tally cs)) :
    residual t l v₀ p ↔ ledgerOK t l [] (oddMin v₀) (closedCount v₀) p := by
  unfold ledgerOK
  rw [show shortList []=0 from rfl,Score.zero_add]
  constructor
  · rintro ⟨w,v,g,b,c⟩
    have h := actual_rest r a u o w g b c
    subst v
    exact ⟨w,g,fun i _ => no_marks w g w.nd (fun _ x => x) rfl i⟩
  · rintro ⟨w,g,_⟩
    exact ⟨w,_,g,rfl,rings_rest _ _⟩

end Bicolor.Phase.Labels
