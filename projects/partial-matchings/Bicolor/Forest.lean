import Bicolor.Graph
namespace Bicolor.Raw
set_option maxHeartbeats 1200000

def fee (i : Nat) : Int := (3*(i:Int)+1)/2
/-- Indexed by the number of internal edges before closure. -/
def ring (n : Nat) : Int :=
  if n=1 then 0 else if n=3 then 5 else (3*((n:Int)+1))/2+1

noncomputable def path (x y : S) (a : G) := U x+U y+a
inductive F : G → Int → Prop where
  | nil : F 0 0
  | plus {a b i j} : F a i → F b j → F (a+b) (i+j)
  | opened {x y n g} : P x y n g → F (path x y g) (fee n)
  | closed {x y n g} : P x y n g → x.c=y.c → F (E x y+g) (ring n)

variable {x y u v : S} {g h a b : G} {i j : Int}
theorem F.move (p : F g i) (e : g=h) (d : i=j) : F h j := e ▸ d ▸ p
theorem F.loose (p : F g i) (w : 0 < g.row x none) :
    ∃ y n a b j, P x y n a ∧ F b j ∧ g=path x y a+b ∧ i=fee n+j := by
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

theorem F.pull (p : F (U x+g) i) :
    ∃ y n a b j, P x y n a ∧ F b j ∧ g=U y+a+b ∧ i=fee n+j := by
  obtain ⟨y,n,a,b,j,q,r,t,d⟩ := p.loose (x:=x) (by simp; omega)
  exact ⟨_,_,_,_,_,q,r,cancel (t.trans (by unfold path; ac_rfl)),d⟩

theorem F.insert (p : F (U x+U y+g) i) (k : x.c=y.c) :
    ∃ j, F (E x y+g) j ∧ j ≤ i+2 := by
  rw [ga] at p
  obtain ⟨z,n,a,b,d,q,r,t,e⟩ := p.pull
  by_cases w : z=y
  · subst z
    have u : g=a+b := cancel (t.trans (ga _ _ _))
    have v := q.parity
    rw [if_pos k] at v
    exact ⟨_,((closed q k).plus r).move (by rw [u]; ac_rfl) rfl,by unfold fee ring at *; repeat' split; all_goals omega⟩
  · have zr := congrArg (fun h : G => h.row y none) t
    simp [q.noU,w] at zr
    obtain ⟨s,m,u,v,l,h,f,c,bill⟩ := r.loose (x:=y) (by omega)
    rw [c] at t
    have g' : g=U z+a+U s+u+v := cancel (t.trans (by unfold path; ac_rfl))
    exact ⟨_,((opened (q.flip.cat h k)).plus f).move (by rw [g']; unfold path; ac_rfl) rfl,
      by unfold fee at *; omega⟩

theorem F.insert_one (p : F (U x+g) i) (k : x.c=y.c) (l : y.c=u.c) :
    ∃ j, F (E x y+E y.rev u.rev+U u+g) j ∧ j ≤ i+3 := by
  obtain ⟨v,n,a,b,d,t,r,e,q⟩ := p.pull
  have h : P y u 1 (E y.rev u.rev) := by
    simpa using (P.pt y).cat (P.pt u).flip (by simp [l])
  exact ⟨_,((opened (t.flip.cat h k)).plus r).move (by rw [e]; unfold path; ac_rfl) rfl,
    by unfold fee at *; omega⟩

def Removed (x y : S) (g : G) (i : Int) : Prop :=
  (∃ j, F (U x+U y+g) j ∧ j ≤ i) ∨ (∃ b, g=E x.rev y.rev+b ∧ F b i)

theorem Removed.frame (p : Removed x y g i) (q : F h j) : Removed x y (g+h) (i+j) := by
  rcases p with ⟨d,f,t⟩|⟨b,e,r⟩
  · exact .inl ⟨_,(f.plus q).move (by ac_rfl) rfl,by omega⟩
  · exact .inr ⟨_,by rw [e]; ac_rfl,r.plus q⟩

theorem Removed.orient {s t : S} (w : (s=x ∧ t=y) ∨ (s=y ∧ t=x))
    (p : Removed s t g i) : Removed x y g i := by
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · unfold Removed at *
    rw [gc (U _) (U _),sym]
    exact p

theorem remove_ring {n : Nat} (p : P x y n g) (k : x.c=y.c) : Removed x y g (ring n) := by
  by_cases h : n=1
  · subst n
    obtain ⟨s,t,u,_,e⟩ := p.peel
    obtain ⟨hy,rfl⟩ := u.zero
    exact .inr ⟨0,by rw [e,hy,rev_rev],.nil⟩
  · have t := p.parity
    rw [if_pos k] at t
    left
    refine ⟨_,.opened p,?_⟩
    unfold fee ring
    split <;> omega

theorem F.break_edge (p : F g i) (k : x.c=y.c) (w : 0 < g.row x (some y)) :
    ∃ h, g=E x y+h ∧ Removed x y h i := by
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
    have u' : E s t = E x y := by
      rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact sym _ _
    refine ⟨U u+U v+b+c,by rw [z,u']; unfold path; ac_rfl,Removed.orient o (.inl ⟨_,
      ((opened l).plus (opened r)).move (by unfold path; ac_rfl) rfl,?_⟩)⟩
    unfold fee; omega
  | @closed u v n a p hv =>
    by_cases h : 0 < a.row x (some y)
    · obtain ⟨s,t,d,f,b,c,l,r,o,e,z⟩ := p.cut h
      have u' : E s t = E x y ∧ s.c=t.c := by
        rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨rfl,k⟩
        · exact ⟨sym _ _,k.symm⟩
      rw [e]
      exact ⟨_,by rw [z,u'.1]; ac_rfl,Removed.orient o (remove_ring (l.flip.cat r.flip hv) u'.2)⟩
    · have r : 0 < (E u v).row x (some y) := by simp only [row_add] at w; omega
      simp only [be] at r
      split at r
      · rename_i e; rcases e with ⟨rfl,rfl⟩
        exact ⟨_,rfl,remove_ring p hv⟩
      · split at r
        · rename_i e; rcases e with ⟨rfl,rfl⟩
          exact ⟨_,by rw [sym u v],remove_ring p.flip hv.symm⟩
        · omega

theorem F.remove (p : F (E x y+g) i) (k : x.c=y.c) : Removed x y g i := by
  obtain ⟨h,e,r⟩ := p.break_edge k (by simp; omega)
  exact (cancel e).symm ▸ r
end Bicolor.Raw
