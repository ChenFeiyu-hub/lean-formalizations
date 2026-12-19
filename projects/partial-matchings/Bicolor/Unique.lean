import Bicolor.Distance
namespace Bicolor.Raw
set_option maxHeartbeats 1500000
variable {x y z u v : S} {g h t : G} {i j : Int} {n m : Nat}

theorem P.follow (p : P x y n g) (q : P x z m h)
    (s : Simple t) (r : Regular t)
    (a : ∃ b, t=g+U y+b) (b : ∃ c, t=h+U z+c) :
    y=z ∧ n=m ∧ g=h := by
  obtain ⟨a,e⟩ := a
  obtain ⟨b,f⟩ := b
  induction n generalizing x g m h a b with
  | zero =>
    obtain ⟨rfl,rfl⟩ := p.zero
    cases m with
    | zero => obtain ⟨rfl,rfl⟩ := q.zero; exact ⟨rfl,rfl,rfl⟩
    | succ m =>
      obtain ⟨w,c,_,_,eq⟩ := q.peel
      have l : 0<t.row x.rev none := by rw [e]; simp; omega
      have k : 0<t.row x.rev (some w) := by rw [f,eq]; simp; omega
      cases s.lower r l k
  | succ n ih =>
    obtain ⟨w,c,p',_,eq⟩ := p.peel
    have k : 0<t.row x.rev (some w) := by rw [e,eq]; simp; omega
    cases m with
    | zero =>
      obtain ⟨rfl,rfl⟩ := q.zero
      have l : 0<t.row x.rev none := by rw [f]; simp; omega
      cases s.lower r l k
    | succ m =>
      obtain ⟨w',d,q',_,ez⟩ := q.peel
      have l : 0<t.row x.rev (some w') := by rw [f,ez]; simp; omega
      have := Option.some.inj (s.lower r k l)
      subst w'
      obtain ⟨e1,e2,e3⟩ := ih p' q' (a:=E x.rev w+a) (b:=E x.rev w+b)
        (by rw [e,eq]; ac_rfl) (by rw [f,ez]; ac_rfl)
      exact ⟨e1,by omega,by rw [eq,ez,e3]⟩

inductive SectionAt (x y : S) : G → Int → Prop where
  | cycle {n a b d} : P x y n a → F b d → SectionAt x y (a+b) (ring n+d)
  | line {u v n m a b c d} : P x u n a → P y v m b → F c d →
      SectionAt x y (a+U u+b+U v+c) (fee (n+m+1)+d)

theorem SectionAt.frame (p : SectionAt x y g i) (q : F h j) : SectionAt x y (g+h) (i+j) := by
  cases p with
  | cycle k l => rw [ga,Int.add_assoc]; exact .cycle k (l.plus q)
  | line k l f => rw [ga,Int.add_assoc]; exact .line k l (f.plus q)

theorem SectionAt.flip (p : SectionAt x y g i) : SectionAt y x g i := by
  cases p with
  | cycle k l => exact .cycle k.flip l
  | @line u v n m a b c d k l f =>
    rw [show a+U u+b+U v+c=b+U v+a+U u+c by ac_rfl,Nat.add_comm n m]
    exact .line l k f

theorem F.section (p : F g i) (w : 0 < g.row x (some y)) :
    ∃ h, g=E x y+h ∧ SectionAt x y h i := by
  induction p with
  | nil => simp at w
  | @plus a b i j l r ih jh =>
    simp only [row_add] at w
    by_cases u : 0 < a.row x (some y)
    · obtain ⟨t,e,v⟩ := ih u
      exact ⟨_,by rw [e]; ac_rfl,v.frame r⟩
    · obtain ⟨t,e,v⟩ := jh (by omega)
      rw [Int.add_comm]
      exact ⟨_,by rw [e]; ac_rfl,v.frame l⟩
  | @opened u v n a p =>
    simp [path] at w
    obtain ⟨s,t,d,f,b,c,l,r,o,e,z⟩ := p.cut w
    have m := SectionAt.line l.flip r F.nil
    rw [add0,Int.add_zero,←e] at m
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,by rw [z]; unfold path; ac_rfl,m⟩
    · exact ⟨_,by rw [z,sym s t]; unfold path; ac_rfl,m.flip⟩
  | @closed u v n a p hv =>
    by_cases h : 0 < a.row x (some y)
    · obtain ⟨s,t,d,f,b,c,l,r,o,e,z⟩ := p.cut h
      have m := SectionAt.cycle (l.flip.cat r.flip hv) F.nil
      rw [add0,Int.add_zero,←e] at m
      rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨_,by rw [z]; ac_rfl,m⟩
      · exact ⟨_,by rw [z,sym s t]; ac_rfl,m.flip⟩
    · have r : 0 < (E u v).row x (some y) := by simp only [row_add] at w; omega
      have m := SectionAt.cycle p F.nil
      rw [add0,Int.add_zero] at m
      simp only [be] at r
      split at r
      · rename_i e; rcases e with ⟨rfl,rfl⟩
        exact ⟨_,rfl,m⟩
      · split at r
        · rename_i e; rcases e with ⟨rfl,rfl⟩
          exact ⟨_,by rw [sym u v],m.flip⟩
        · omega

theorem F.unframe (p : F g i) (q : F (g+h) j) (s : Simple (g+h)) : F h (j-i) := by
  induction p generalizing h j with
  | nil => simpa using q
  | @plus a b u v l r ih jh =>
    rw [ga] at q s
    have sp : Simple (b+h) := by intro x; have := s x; simp only [deg_add] at *; omega
    exact (jh (ih q s) sp).move rfl (by omega)
  | @opened x y n a k =>
    obtain ⟨z,m,b,c,d,w,f,e,t⟩ := q.loose (x:=x) (by simp [path]; omega)
    obtain ⟨rfl,rfl,rfl⟩ := k.follow w s q.reg ⟨U x+h,by unfold path; ac_rfl⟩
      ⟨U x+c,by rw [e]; unfold path; ac_rfl⟩
    exact f.move (cancel e).symm (by omega)
  | @closed x y n a k l =>
    rw [ga] at q s
    obtain ⟨b,e,z⟩ := q.section (x:=x) (y:=y) (by simp; omega)
    have eq := cancel e
    have t : Simple (U x+U y+(a+h)) := by intro v; have := s v; simpa using this
    have v : Regular (U x+U y+(a+h)) := by
      rcases q.remove l with ⟨_,f,_⟩|⟨d,ee,f⟩
      · exact f.reg
      · rw [ee]; exact ((regularRow _ _).plus (regularRow _ _)).plus ((regE _ _).plus f.reg)
    cases z with
    | @cycle m c d r w f =>
      obtain ⟨_,rfl,rfl⟩ := k.follow w t v ⟨U x+h,by ac_rfl⟩ ⟨U x+d,by rw [eq]; ac_rfl⟩
      exact f.move (cancel eq).symm (by omega)
    | @line u w m n' b c d r u1 _ _ =>
      obtain ⟨rfl,_,_⟩ := k.follow u1 t v ⟨U x+h,by ac_rfl⟩
        ⟨U x+U y+c+U w+d,by rw [eq]; ac_rfl⟩
      have bad := t y
      rw [eq] at bad
      simp at bad
      omega

theorem F.unique (p : F g i) (q : F g j) (s : Simple g) : i=j := by
  have z : F (0:G) (j-i) := p.unframe (by simpa) (by simpa)
  have e := z.zero_in (t:=0) ⟨0,by simp⟩ (by simp [Simple]) (by simp [Solved]) z.reg
  omega

theorem Move.rev (p : Move g h i) : Move h g i := by
  cases p <;> constructor <;> assumption

theorem Run.lower (p : Run g h i) (s : Simple g) (d : Solved h) (f : F g j) : j ≤ i := by
  induction p generalizing j with
  | done => rw [f.zero_in ⟨0,by simp⟩ s d f.reg]; omega
  | step e _ ih =>
    obtain ⟨a,q,_⟩ := f.step e
    obtain ⟨b,w,l⟩ := q.step e.rev
    have u := f.unique w s
    have v := ih (fun i => by rw [← e.degree]; exact s i) d q
    omega

theorem F.distance (p : F g i) (s : Simple g) :
    Minimum (Finishes g) id i := by
  refine ⟨?_,i,p.pay,rfl⟩
  rintro d ⟨h,u,v⟩
  exact u.lower s v p
end Bicolor.Raw
