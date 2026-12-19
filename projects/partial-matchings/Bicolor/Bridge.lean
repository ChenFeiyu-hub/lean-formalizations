import Bicolor.Expand
namespace Bicolor.Raw
open Routing
set_option maxHeartbeats 1500000

/-- A decomposition retains the unaffected graph g and the precise
    contribution of every path that meets the boundary. -/
structure Split (x : Cut) (l : List K) (d : D) (g : G) (i : Int) : Prop where
  source : Source l d
  counts : From x l
  hidden : F g i
  book : 2*i+d.w=2*x.D0-x.o+3*(x.f.reds+x.f.blues)

variable {x : Cut} {l : List K} {d e : D} {g : G} {i : Int}

theorem record_bill (p : Split x l d g i) (cs : List Coupon) (y : Completion x)
    (eq : y.s=tally cs) :
    2*y.cost=2*i+d.w+total adjust cs+y.w.u+2*y.w.L := by
  have ev := y.integer_bill
  have w := p.book
  have b := bill_used cs
  rw [←eq] at b
  unfold Completion.cost Short.e Cut.r at *
  omega

theorem Split.read (p : Split x l d g i) (w : Sew d e) (v : Empty e) :
    ∃ y : Completion x, F (g+e.body) y.cost := by
  obtain ⟨k,j,t,h,c⟩ := p.source.read w v
  obtain ⟨cs,r,u,L,q,z,b⟩ := t.split
  obtain ⟨a,h1,h2⟩ := z.project p.counts q
  let y : Completion x := ⟨_,coupon_fits p.counts q,a⟩
  have eq := record_bill p cs y rfl
  change y.w.u=u at h1
  change y.w.L=L at h2
  exact ⟨y,(p.hidden.plus h).move rfl (by omega)⟩

theorem Split.write (p : Split x l d g i) (y : Completion x) :
    ∃ e j, Sew d e ∧ Empty e ∧ F (g+e.body) j ∧ j≤y.cost := by
  let cs := y.s.coupons
  have tc : tally cs=y.s := tally_coupons y.fits
  obtain ⟨r,q⟩ := pick_coupons p.counts (cs:=cs) (by rw [tc]; exact y.fits)
  have ex : ∃ a, Packing r a ∧ a≤y.w.u+2*y.w.L := by
    have gen (s : Short) (w : Wiring x s) (h : tally cs=s) :
        ∃ a, Packing r a ∧ a≤w.u+2*w.L := by
      subst s
      exact expand p.counts q w
    exact gen _ y.w tc
  obtain ⟨a,w,v⟩ := ex
  obtain ⟨f,j,t,k,r1,h⟩ :=
    (Packing.perm q.symm ((coupons_pack cs).add w)).realize p.source
  have eq := record_bill p cs y tc.symm
  exact ⟨_,_,t,k,p.hidden.plus r1,by omega⟩

theorem Split.optimal (p : Split x l d g i)
    (s : ∀ e, Sew d e → Empty e → Simple (g+e.body)) :
    ∃ e, Sew d e ∧ Empty e ∧ F (g+e.body) x.value ∧
      ∃ y : Completion x, y.s=canonical x ∧ y.cost=x.value := by
  obtain ⟨y,c,_,h⟩ := canonical_minimizer x
  obtain ⟨e,j,w,k,t,q⟩ := p.write y
  -- The exact price at a simple realization follows from read + uniqueness.
  obtain ⟨v,f⟩ := p.read w k
  have := t.unique f (s e w k)
  have := v.lower
  exact ⟨e,w,k,t.move rfl (by omega),y,c,h⟩
end Bicolor.Raw
