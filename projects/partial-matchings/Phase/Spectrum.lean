import Phase.Conditional

/-! Uniqueness of *every* additive statistic, not just the price. This is
the unframing argument from Raw.Forest/Raw.Unique, with an arbitrary
component valuation. A zero-length isolated vertex is retained. -/
namespace Bicolor.Phase.Spectrum
open Raw Routing
open Edits (Part)
set_option maxHeartbeats 1800000

def pval (μ : Part → Int) (n : Nat) := μ (.P n)
def cval (μ : Part → Int) (n : Nat) := μ (.C (n/2))
inductive Measure (μ : Part → Int) : G → Int → Prop where
  | nil : Measure μ 0 0
  | plus {a b i j} : Measure μ a i → Measure μ b j → Measure μ (a+b) (i+j)
  | opened {x y n g} : P x y n g → Measure μ (path x y g) (pval μ n)
  | closed {x y n g} : P x y n g → x.c=y.c → Measure μ (E x y+g) (cval μ n)

variable {x y u v : S} {g h a b : G} {i j : Int} {μ : Part → Int}
theorem Measure.move (p : Measure μ g i) (e : g=h) (d : i=j) : Measure μ h j := e ▸ d ▸ p
theorem Measure.forget (p : Measure μ g i) : ∃ d,F g d := by
  induction p with
  | nil => exact ⟨_,.nil⟩
  | plus _ _ ih jh =>
    obtain ⟨_,u⟩ := ih
    obtain ⟨_,v⟩ := jh
    exact ⟨_,.plus u v⟩
  | opened h => exact ⟨_,.opened h⟩
  | closed h v => exact ⟨_,.closed h v⟩

theorem Measure.valid (p : Measure μ g i) : Regular g := by
  obtain ⟨_,h⟩ := p.forget
  exact h.reg

theorem measure (μ : Part → Int) {z} (p : Parts g z) : Measure μ g (total μ z) := by
  induction p with
  | nil => exact .nil
  | plus _ _ ih jh => rw [total_append];exact ih.plus jh
  | line h => rw [total,total,Int.add_zero];exact .opened h
  | @cycle x y k g h e =>
    rw [total,total,Int.add_zero]
    exact (Measure.closed (μ:=μ) h e).move rfl (by unfold cval;rw [show (2*k+1)/2=k by omega])

theorem Measure.loose (p : Measure μ g i) (w : 0 < g.row x none) :
    ∃ y n a b j, P x y n a ∧ Measure μ b j ∧ g=path x y a+b ∧ i=pval μ n+j := by
  induction p with
  | nil => simp at w
  | @plus a b i j l r ih jh =>
    simp only [row_add] at w
    by_cases u : 0 < a.row x none
    · obtain ⟨y,n,h,t,d,k,s,e,q⟩ := ih u
      exact ⟨_,_,_,_,_,k,s.plus r,by rw [e]; ac_rfl,by omega⟩
    · obtain ⟨y,n,h,t,d,k,s,e,q⟩ := jh (by omega)
      exact ⟨_,_,_,_,_,k,s.plus l,by rw [e]; ac_rfl,by omega⟩
  | @opened u v n g p =>
    simp [path,p.noU] at w
    by_cases k : u=x
    · subst u; exact ⟨_,_,_,_,_,p,.nil,by simp,by simp⟩
    · have : v=x := by by_cases q : v=x <;> simp_all
      subst v
      exact ⟨_,_,_,_,_,p.flip,.nil,by simp [path,gc (U u) (U x)],by simp⟩
  | closed p _ => simp [p.noU] at w

inductive Section (μ : Part → Int) (x y : S) : G → Int → Prop where
  | cycle {n a b d} : P x y n a → Measure μ b d → Section μ x y (a+b) (cval μ n+d)
  | line {u v n m a b c d} : P x u n a → P y v m b → Measure μ c d →
      Section μ x y (a+U u+b+U v+c) (pval μ (n+m+1)+d)

theorem Section.frame (p : Section μ x y g i) (q : Measure μ h j) : Section μ x y (g+h) (i+j) := by
  cases p with
  | cycle k l => rw [ga,Int.add_assoc]; exact .cycle k (l.plus q)
  | line k l f => rw [ga,Int.add_assoc]; exact .line k l (f.plus q)

theorem Section.flip (p : Section μ x y g i) : Section μ y x g i := by
  cases p with
  | cycle k l => exact .cycle k.flip l
  | @line u v n m a b c d k l f =>
    rw [show a+U u+b+U v+c=b+U v+a+U u+c by ac_rfl,Nat.add_comm n m]
    exact .line l k f

theorem Measure.section (p : Measure μ g i) (w : 0 < g.row x (some y)) :
    ∃ h, g=E x y+h ∧ Section μ x y h i := by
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
    have m := Section.line l.flip r (Measure.nil (μ:=μ))
    rw [add0,Int.add_zero,←e] at m
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,by rw [z]; unfold path; ac_rfl,m⟩
    · exact ⟨_,by rw [z,sym s t]; unfold path; ac_rfl,m.flip⟩
  | @closed u v n a p hv =>
    by_cases h : 0 < a.row x (some y)
    · obtain ⟨s,t,d,f,b,c,l,r,o,e,z⟩ := p.cut h
      have m := Section.cycle (l.flip.cat r.flip hv) (Measure.nil (μ:=μ))
      rw [add0,Int.add_zero,←e] at m
      rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨_,by rw [z]; ac_rfl,m⟩
      · exact ⟨_,by rw [z,sym s t]; ac_rfl,m.flip⟩
    · have r : 0 < (E u v).row x (some y) := by simp only [row_add] at w; omega
      have m := Section.cycle p (Measure.nil (μ:=μ))
      rw [add0,Int.add_zero] at m
      simp only [be] at r
      split at r
      · rename_i e; rcases e with ⟨rfl,rfl⟩
        exact ⟨_,rfl,m⟩
      · split at r
        · rename_i e; rcases e with ⟨rfl,rfl⟩
          exact ⟨_,by rw [sym u v],m.flip⟩
        · omega

theorem Measure.unframe (p : Measure μ g i) (q : Measure μ (g+h) j) (s : Simple (g+h)) : Measure μ h (j-i) := by
  induction p generalizing h j with
  | nil => simpa using q
  | @plus a b u v l r ih jh =>
    rw [ga] at q s
    have sp : Simple (b+h) := by intro x; have := s x; simp only [deg_add] at *; omega
    exact (jh (ih q s) sp).move rfl (by omega)
  | @opened x y n a k =>
    obtain ⟨z,m,b,c,d,w,f,e,t⟩ := q.loose (x:=x) (by simp [path]; omega)
    obtain ⟨rfl,rfl,rfl⟩ := k.follow w s q.valid ⟨U x+h,by unfold path; ac_rfl⟩
      ⟨U x+c,by rw [e]; unfold path; ac_rfl⟩
    exact f.move (cancel e).symm (by omega)
  | @closed x y n a k l =>
    rw [ga] at q s
    obtain ⟨b,e,z⟩ := q.section (x:=x) (y:=y) (by simp; omega)
    have eq := cancel e
    have t : Simple (U x+U y+(a+h)) := by intro v; have := s v; simpa using this
    have v : Regular (U x+U y+(a+h)) := by
      obtain ⟨_,fr⟩ := q.forget
      rcases fr.remove l with ⟨_,f,_⟩|⟨d,ee,f⟩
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



theorem Measure.zero (h : Measure μ g i) (v : ∀ j,g.deg j=0) : i=0 := by
  induction h with
  | nil => rfl
  | @opened x => have e := v x;simp [path] at e
  | @closed x => have e := v x;simp at e
  | plus _ _ ih jh =>
    rw [ih (fun j => by specialize v j;rw [deg_add] at v;omega),
      jh (fun j => by specialize v j;rw [deg_add] at v;omega),Int.add_zero]

theorem invariance {z w} (v : Parts g z) (u : Parts g w) (s : Simple g)
    (μ : Part → Int) : total μ z=total μ w := by
  have e : Measure μ (0:G) (total μ w-total μ z) :=
    (measure μ v).unframe (by simpa using measure μ u) (by simpa using s)
  have := e.zero (fun _ => rfl)
  omega

theorem readings {z w} (v : Parts g z) (u : Parts g w) (s : Simple g) :
    report z=report w := by
  apply Score.ext <;> exact invariance v u s _

end Bicolor.Phase.Spectrum
