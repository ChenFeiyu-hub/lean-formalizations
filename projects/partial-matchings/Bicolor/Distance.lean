import Bicolor.Moves
namespace Bicolor.Raw
set_option maxHeartbeats 1700000
variable {x y z : S} {g h t : G} {i j : Int}

def Regular (g : G) := ∀ p a b, a≠b → g.row p a+g.row p b ≤ g.deg p
theorem Regular.plus (p : Regular g) (q : Regular h) : Regular (g+h) := by
  intro x a b ne
  have := p x a b ne
  have := q x a b ne
  simp; omega
theorem regularRow (x : S) (a : Option S) : Regular (atRow x a) := by
  intro i j k ne
  simp [atRow]
  repeat' split
  all_goals first | omega | simp_all
theorem regE (x y : S) : Regular (E x y) := (regularRow _ _).plus (regularRow _ _)
theorem P.reg {n} (p : P x y n g) : Regular g := by
  induction p with
  | pt => simp [Regular]
  | cat _ _ _ l r => exact (l.plus (regE _ _)).plus r
theorem F.reg (f : F g i) : Regular g := by
  induction f with
  | nil => simp [Regular]
  | plus _ _ l r => exact l.plus r
  | opened p => exact ((regularRow _ _).plus (regularRow _ _)).plus p.reg
  | closed p _ => exact (regE _ _).plus p.reg

theorem Simple.lower (s : Simple g) (r : Regular g)
    {a b} (p : 0<g.row x a) (q : 0<g.row x b) : a=b := by
  apply Classical.byContradiction
  intro ne
  have := r x a b ne
  have := s x
  omega

theorem F.zero_in (p : F g i) (v : ∃ h, t=g+h) (s : Simple t) (a : Solved t)
    (r : Regular t) : i=0 := by
  induction p with
  | nil => rfl
  | @plus g h u w _ _ l k =>
    obtain ⟨q,e⟩ := v
    rw [l ⟨h+q,by rw [e]; ac_rfl⟩,k ⟨g+q,by rw [e]; ac_rfl⟩,Int.add_zero]
  | @opened x y n g p =>
    obtain ⟨q,eq⟩ := v
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨u,b,k,_,e⟩ := p.peel
      have left : 0<t.row x none := by rw [eq]; simp [path]; omega
      have right := a x.rev u (by rw [eq,e]; simp [path]; omega)
      rw [rev_rev] at right
      cases s.lower r left right
  | @closed x y n g p c =>
    obtain ⟨q,eq⟩ := v
    have hp := p.parity
    rw [if_pos c] at hp
    match n with
    | 0 => omega
    | 1 => rfl
    | n+2 =>
      obtain ⟨u,b,k,_,e⟩ := p.peel
      have left : 0<t.row x.rev (some u) := by rw [eq,e]; simp; omega
      have right := a x y (by rw [eq]; simp; omega)
      have h : u=y.rev := Option.some.inj (s.lower r left right)
      obtain ⟨z,d,_,_,m⟩ := k.peel
      rw [h,rev_rev] at m
      have w := s y
      rw [eq,e,m] at w
      simp only [de,deg_add,if_true] at w
      omega

theorem Run.simple (p : Run g h i) (s : Simple g) : Simple h := by
  induction p with
  | done => exact s
  | step e _ ih =>
    apply ih
    intro x
    rw [←e.degree]
    exact s x

theorem loose_pair (x y : S) : Solved (U x+U y) := by simp [Solved]
theorem P.pay {x y : S} {g : G} {n : Nat} (p : P x y n g) : Finishes (path x y g) (fee n) := by
  match n with
  | 0 =>
    obtain ⟨rfl,rfl⟩ := p.zero
    rw [path,add0]
    exact .of_solved (loose_pair _ _)
  | n+1 =>
    have red (u v : S) (a : G) (w : P u v (n+1) a) (k : u.c=true) :
        Finishes (path u v a) (fee (n+1)) := by
      obtain ⟨b,m,h,c,e⟩ := w.peel
      cases n with
      | zero =>
        obtain ⟨rfl,rfl⟩ := h.zero
        have d : b.rev.c=true := by simp_all
        have step := Move.add 0 k d
        have z : Finishes (E u b.rev+0+E u.rev b) 0 :=
          .of_solved (by simpa using common u b.rev)
        have f := Finishes.step (step.frame (E u.rev b)) z
        exact f.move (by rw [e]; simp [path]) rfl
      | succ l =>
        obtain ⟨b',m',t,c',e'⟩ := h.peel
        have d : b.rev.c=true := by simp_all
        have w := Move.one (U v+m'+E u.rev b) d (c' ▸ d) k
        have f := P.pay t
        have e0 : Finishes (E b.rev u+E u.rev b) 0 :=
          .of_solved (by rw [sym b.rev u]; simpa using common u b.rev)
        have f' := (e0.frame f).move
          (h:=E b.rev u+U b'+(U v+m'+E u.rev b)) (by unfold path; ac_rfl) rfl
        exact (Finishes.step w f').move (by rw [e,e']; unfold path; ac_rfl)
          (by unfold fee; omega)
    by_cases k : x.c=true
    · exact red _ _ _ p k
    by_cases u : y.c=true
    · exact (red _ _ _ p.flip u).move (by unfold path; ac_rfl) rfl
    obtain ⟨b,m,h,c,e⟩ := p.peel
    have d : x.rev.c=true := by simp [k]
    have w := Move.drop (U x+U y+m) d (c ▸ d)
    have f := P.pay h
    have fv := ((Finishes.of_solved (loose_pair x x.rev)).frame f).move
      (h:=U x.rev+U b+(U x+U y+m)) (by unfold path; ac_rfl) rfl
    have t := p.parity
    have hxy : x.c=y.c := by simp [Bool.eq_false_iff.mpr k,Bool.eq_false_iff.mpr u]
    rw [if_pos hxy] at t
    exact (Finishes.step w fv).move (by rw [e]; unfold path; ac_rfl) (by unfold fee; omega)
termination_by n

theorem P.cycleRed {n : Nat} (p : P x y n g) (r : x.c=true) (s : y.c=true) :
    Finishes (E x y+g) (ring n) := by
  have t := p.parity
  rw [if_pos (r.trans s.symm)] at t
  by_cases l : n=1
  · subst n
    obtain ⟨z,a,k,_,e⟩ := p.peel
    obtain ⟨rfl,rfl⟩ := k.zero
    exact .of_solved (by rw [e,add0]; simpa using common x z.rev)
  by_cases h : n=3
  · subst n
    obtain ⟨b,m,j,c,e⟩ := p.peel
    obtain ⟨u,f,k,c',d⟩ := j.peel
    obtain ⟨v,a,w,_,o⟩ := k.peel
    obtain ⟨rfl,rfl⟩ := w.zero
    have z : b.rev.c=true := by simp_all
    have z' : u.c=true := c' ▸ z
    have mv := Move.two (E x.rev b+E u.rev v) r s z z'
    have sol : Solved (E x b.rev + E v.rev u + (E x.rev b + E u.rev v)) := by
      have hh := (common x b.rev).add (common v.rev u)
      simp only [rev_rev] at hh
      rw [sym u.rev v,show E x b.rev+E v.rev u+(E x.rev b+E v u.rev)=
        E x b.rev+E x.rev b+(E v.rev u+E v u.rev) by ac_rfl]
      exact hh
    exact (Finishes.step mv (.of_solved sol)).move
      (by rw [e,d,o,add0]; ac_rfl) rfl
  · exact (Finishes.step (Move.drop g r s) p.pay).move rfl
      (by unfold ring fee; simp [l,h]; omega)

theorem F.pay (p : F g i) : Finishes g i := by
  induction p with
  | nil => exact .of_solved (by simp [Solved])
  | plus _ _ l r => exact l.frame r
  | opened k => exact k.pay
  | @closed x y n a q e =>
    cases c : x.c with
    | true => exact q.cycleRed c (e ▸ c)
    | false =>
      have h := q.parity
      rw [if_pos e] at h
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨z,b,r,k,o⟩ := q.peel
        have t := (P.pt x.rev).cat r.flip (by simp [e])
        have a' := t.cycleRed (by simp [c]) (by rw [←k]; simp [c])
        rw [zeroAdd,Nat.zero_add,rev_rev] at a'
        exact a'.move (by rw [o]; ac_rfl) rfl

end Bicolor.Raw
