import Phase.Listed

/-! The exact gap for a clean stock, then lifting across all direct paths.
The witness result also certifies absence of unreported short circles. -/
namespace Bicolor.Phase
open Routing Tile
open Raw (fours tally)
set_option maxHeartbeats 2000000

variable {x : Book} {s : Short} {i j : Int} {y : Score} {l r : List Tile}

def Book.target (x : Book) := -6*x.k-2*(x.h+x.j)+q x.a x.b x.m+2*x.c
def Book.result (x : Book) (s : Short) := namedShort s + Score.rest (x.Q s) (x.C s)

theorem Holds.gap (h : Holds x s) (i j : Int) :
    (namedShort s+Score.rest i j).charge-x.target =
      2*x.E s+2*(x.h-s.h)+(i-x.Q s)+2*(j-x.C s) := by
  have a := A_flow x.valid.bm x.valid.pa x.valid.pb
  have b := A_flow h.bounds.bm h.bounds.pa h.bounds.pb
  have c := h.change.1
  simp only [Book.target,Book.E,Book.Q,Book.C,Book.c,net,Score.charge,Score.add_k,
    Score.add_v,Score.add_u,Score.add_l,namedShort,fours,Score.short,Score.rest] at *
  unfold Book.e at *
  omega

theorem Holds.lower (h : Holds x s) (a : x.Q s≤i) (b : x.C s≤j) :
    x.target≤(namedShort s+Score.rest i j).charge ∧
    ((namedShort s+Score.rest i j).charge=x.target →
      Listed x s ∧ i=x.Q s ∧ j=x.C s) := by
  have e := h.gap i j
  have w := h.delta
  have u := h.Ebound
  have g := h.p0
  have v : s.h≤x.h := by unfold Short.h Book.h;omega
  unfold pos at u
  exact ⟨by omega,fun _ => ⟨h.identify (by omega) (by omega),by omega,by omega⟩⟩

theorem Listed.charge (p : Listed x s) : (x.result s).charge=x.target := by
  obtain ⟨h,k,m⟩ := p.resources
  have := h.gap (x.Q s) (x.C s)
  unfold Book.result
  omega

theorem Listed.unique {u : Short} (p : Listed x s) (q : Listed x u)
    (k : s.k=u.k) (j : fours s=fours u) : s=u := by
  rcases p with ⟨a,_,_,rfl⟩|⟨_,rfl⟩ <;> rcases q with ⟨b,_,_,rfl⟩|⟨_,rfl⟩
  · simp only [fours,regular_j] at j
    have v : (x.regular a).h=(x.regular b).h := rfl
    have w : (x.regular a).p=(x.regular b).p := rfl
    rw [show a=b by omega]
  · simp [Book.regular,Book.alternate] at k;omega
  · simp [Book.regular,Book.alternate] at k;omega
  · rfl

theorem Trace.clean_bound (p : Trace l y) (h : evenSides l) (v : regular l) :
    (inspect l h).target≤y.charge ∧
     (y.charge=(inspect l h).target ↔ ∃ s,Listed (inspect l h) s ∧ y=(inspect l h).result s) := by
  obtain ⟨cs,r,i,j,u,t,e⟩ := p.split v
  obtain ⟨z,g,k⟩ := after_pick h u
  have a := t.lower_odd z
  have b := t.optimize_circles.1
  rw [g] at a
  rw [k] at b
  have w := (available h u).lower a b
  rw [e,shortList]
  refine ⟨w.1,fun f => ?_,?_⟩
  · obtain ⟨m,rfl,rfl⟩ := w.2 f
    exact ⟨_,m,rfl⟩
  · rintro ⟨s,c,d⟩
    rw [d];exact c.charge

/-- Any specific choice in a listed layer. Equal treatment of all
remaining circles cannot hide an additional discounted short cycle. -/
theorem no_extra {h : evenSides l} (v : regular l)
    {cs : List Coupon} (u : l.Perm (takeOut cs++r))
    (p : Listed (inspect l h) (tally cs))
    (q : Rem r (oddMin r) (closedCount r)) :
    Trace r (.rest (oddMin r) (closedCount r)) := by
  obtain ⟨w,t,e,f⟩ := q.real
  have d := (Trace.perm u.symm ((trace_shorts cs).add t)).clean_bound h v
  have a := d.1
  have b := p.charge
  obtain ⟨_,k,m⟩ := after_pick h u
  unfold Book.result at b
  rw [Score.add,←k,←m,show (Score.rest (oddMin r) (closedCount r)).charge=
      oddMin r+2*closedCount r by simp [Score.rest,Score.charge]] at b
  rw [Score.add,shortList] at a
  rw [←f (by omega)]
  exact t

theorem any_choice {h : evenSides l} (v : regular l)
    {cs : List Coupon} (u : l.Perm (takeOut cs++r))
    (p : Listed (inspect l h) (tally cs)) :
    Trace l ((inspect l h).result (tally cs)) := by
  obtain ⟨z,k,m⟩ := after_pick h u
  have t := no_extra v u p (attain_both z)
  rw [k,m] at t
  exact .perm u.symm (.add (trace_shorts cs) t)

theorem Listed.attain {h : evenSides l} (p : Listed (inspect l h) s) (v : regular l) :
    Trace l ((inspect l h).result s) := by
  have a := p.resources.1
  have b := will_fit a
  obtain ⟨r,u⟩ := pick (cs:=s.coupons) (by rw [b];exact a)
  have e := any_choice (h:=h) v u (by rw [b];exact p)
  rw [b] at e
  exact e

def book (l : List Tile) (h : evenSides l) : Book := inspect (clean l) (still_even h)
def best (l : List Tile) (h : evenSides l) := (direct l).charge+(book l h).target
def answer (l : List Tile) (h : evenSides l) (s : Short) := direct l+(book l h).result s

theorem Listed.witness {h : evenSides l} (p : Listed (book l h) s) : Trace l (answer l h s) :=
  restore (p.attain (clean_ok l))

theorem Listed.best_score {h : evenSides l} (p : Listed (book l h) s) :
    (answer l h s).charge=best l h := by rw [answer,Score.add,p.charge];rfl

theorem Misses.lower {a b j : Int} (t : Misses l y a b j) (h : evenSides l) :
    best l h+6*a+2*b-2*j≤y.charge ∧ best l h+5*a+2*b≤y.charge := by
  obtain ⟨_,u,e,_⟩ := t.sieve
  have z := (u.clean_bound (still_even h) (clean_ok _)).1
  have r := t.sign
  rw [Score.add] at e
  unfold best book
  omega

theorem Trace.test (t : Trace l y) (h : evenSides l) :
    best l h≤y.charge ∧
    (y.charge=best l h ↔ ∃ s,Listed (book l h) s ∧ y=answer l h s) := by
  obtain ⟨a,b,j,g⟩ := t.misses
  have sign := g.sign
  have low := (g.lower h).2
  refine ⟨by omega,fun u => ?_,?_⟩
  · obtain ⟨w,z,_,m⟩ := g.sieve
    have e := m (by omega)
    rw [e,Score.add,best] at u
    obtain ⟨s,v,q⟩ := (z.clean_bound (still_even h) (clean_ok _)).2.mp (Int.add_left_cancel u)
    exact ⟨s,v,by rw [e,q];rfl⟩
  · rintro ⟨s,q,rfl⟩
    exact q.best_score

theorem first (x : Book) : Listed x (x.regular 0) :=
  .inl ⟨0,Int.le_refl _,x.width_info.1,rfl⟩

end Bicolor.Phase
