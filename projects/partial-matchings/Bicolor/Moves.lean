import Bicolor.Forest
namespace Bicolor.Raw
set_option maxHeartbeats 1800000
variable {x y u v : S} {g h a b : G} {i j : Int}

/-- Only red sockets may be changed. The two orders of add/drop,
    single replacement and both double reconnections are covered. -/
inductive Move : G → G → Int → Prop where
  | add (g) {x y : S} (r : x.c=true) (s : y.c=true) :
      Move (U x+U y+g) (E x y+g) 2
  | drop (g) {x y : S} (r : x.c=true) (s : y.c=true) :
      Move (E x y+g) (U x+U y+g) 2
  | one (g) {x y u : S} (r : x.c=true) (s : y.c=true) (t : u.c=true) :
      Move (E x y+U u+g) (E x u+U y+g) 3
  | two (g) {x y u v : S} (r : x.c=true) (s : y.c=true) (t : u.c=true) (w : v.c=true) :
      Move (E x y+E u v+g) (E x u+E y v+g) 5

inductive Run : G → G → Int → Prop where
  | done (x) : Run x x 0
  | step {x y z d k} : Move x y d → Run y z k → Run x z (d+k)

def Finishes (g : G) (d : Int) := ∃ h, Run g h d ∧ Solved h

theorem Move.degree (p : Move g h i) (s : S) : g.deg s=h.deg s := by
  cases p <;> simp only [deg_add,du,de] <;> omega

theorem Move.blue (p : Move g h i) (s : S) (hs : s.c=false) (w) : g.row s w=h.row s w := by
  have k (a : S) (ha : a.c=true) : a≠s := fun e => by rw [e,hs] at ha; contradiction
  cases p with
  | add _ r t | drop _ r t => simp [E,U,atRow,k _ r,k _ t]
  | one _ r t u => simp [E,U,atRow,k _ r,k _ t,k _ u]
  | two _ r t u v => simp [E,U,atRow,k _ r,k _ t,k _ u,k _ v]

theorem Move.frame (p : Move g h i) (t : G) : Move (g+t) (h+t) i := by
  cases p <;> rw [ga _ _ t,ga _ _ t] <;> constructor <;> assumption

theorem Run.frame (p : Run g h i) (t : G) : Run (g+t) (h+t) i := by
  induction p with
  | done => exact .done _
  | step e _ ih => exact .step (e.frame t) ih

theorem Run.seq (p : Run g h i) (q : Run h a j) : Run g a (i+j) := by
  induction p with
  | done => simpa using q
  | step e _ ih => rw [Int.add_assoc]; exact .step e (ih q)

theorem Finishes.frame (p : Finishes g i) (q : Finishes h j) : Finishes (g+h) (i+j) := by
  obtain ⟨a,l,s⟩ := p
  obtain ⟨b,r,t⟩ := q
  refine ⟨b+a,?_,t.add s⟩
  have u := l.frame h
  rw [gc a h] at u
  exact u.seq (r.frame a)

theorem Finishes.step (p : Move g h i) (q : Finishes h j) : Finishes g (i+j) :=
  let ⟨_,s,t⟩ := q; ⟨_,.step p s,t⟩

theorem Finishes.of_solved (h : Solved g) : Finishes g 0 := ⟨_,.done _,h⟩
theorem Finishes.move (p : Finishes g i) (e : g=h) (d : i=j) : Finishes h j := e ▸ d ▸ p

theorem F.one (r : x.c=true) (s : y.c=true) (t : u.c=true) (f : F (E x y+U u+g) i) :
    ∃ j, F (E x u+U y+g) j ∧ j≤i+3 := by
  rw [ga] at f
  rcases f.remove (r.trans s.symm) with ⟨d,h,w⟩ | ⟨a,e,p⟩
  · obtain ⟨l,k,z⟩ := (h.move (h:=U x+U u+(U y+g)) (by ac_rfl) rfl).insert (r.trans t.symm)
    exact ⟨_,k.move (by ac_rfl) rfl,by omega⟩
  · have z := congrArg (fun b : G => b.row u none) e
    simp at z
    obtain ⟨v,n,b,c,d,q,k,m,l⟩ := p.loose (x:=u) (by omega)
    have gh : g=E x.rev y.rev+U v+b+c := cancel (e.trans (by rw [m]; unfold path; ac_rfl))
    have ha : F (U u+(U v+b+c)) i := p.move (by rw [m]; unfold path; ac_rfl) rfl
    obtain ⟨d,a',b'⟩ := ha.insert_one (t.trans r.symm) (r.trans s.symm)
    exact ⟨_,a'.move (by rw [gh,sym u x]; ac_rfl) rfl,b'⟩

theorem insert_after {x y u v : S} (r : x.c=true) (s : y.c=true) (t : u.c=true) (w : v.c=true)
    (p : F (U x+U y+g) i) :
    ∃ j, F (E x u+E y v+(E u.rev v.rev+g)) j ∧ j≤i+5 := by
  rw [ga] at p
  obtain ⟨d,q,l⟩ := p.insert_one (r.trans t.symm) (t.trans w.symm)
  obtain ⟨m,h,z⟩ := (q.move (h:=U y+U v+(E x u+E u.rev v.rev+g)) (by ac_rfl) rfl).insert (s.trans w.symm)
  exact ⟨_,h.move (by ac_rfl) rfl,by omega⟩

theorem two_common (r : x.c=true) (s : y.c=true) (t : u.c=true) (w : v.c=true) :
    F (E x u+E y v+(E x.rev y.rev+E u.rev v.rev)) 5 := by
  have h : P x y 1 (E x.rev y.rev) := by
    simpa using (P.pt x).cat (P.pt y).flip (by simp [r,s])
  have k : P v u 1 (E v.rev u.rev) := by
    simpa using (P.pt v).cat (P.pt u).flip (by simp [t,w])
  exact (F.closed (h.cat k (s.trans w.symm)) (r.trans t.symm)).move
    (by rw [sym v.rev u.rev]; ac_rfl) rfl

theorem F.two (r : x.c=true) (s : y.c=true) (t : u.c=true) (w : v.c=true)
    (p : F (E x y+E u v+g) i) :
    ∃ j, F (E x u+E y v+g) j ∧ j≤i+5 := by
  rw [ga] at p
  rcases p.remove (r.trans s.symm) with ⟨d,h,l⟩|⟨b,e,h⟩
  · have he := h.move (h:=E u v+(U x+U y+g)) (by ac_rfl) rfl
    rcases he.remove (t.trans w.symm) with ⟨k,z,a⟩|⟨b,e,a⟩
    · obtain ⟨l1,p1,q1⟩ := (z.move (h:=U x+U u+(U y+U v+g)) (by ac_rfl) rfl).insert (r.trans t.symm)
      obtain ⟨l2,p2,q2⟩ := (p1.move (h:=U y+U v+(E x u+g)) (by ac_rfl) rfl).insert (s.trans w.symm)
      exact ⟨_,p2.move (by ac_rfl) rfl,by omega⟩
    · have zb := congrArg (fun b : G => b.row x none) e
      simp at zb
      obtain ⟨z,n,c,f,l1,m1,n1,e1,w1⟩ := a.loose (x:=x) (by omega)
      have g1 : U y+g=E u.rev v.rev+(U z+c+f) := cancel ((ga (U x) (U y) g).symm.trans (e.trans (by rw [e1]; unfold path; ac_rfl)))
      have fy := (a.move (h:=U x+(U z+c+f)) (by rw [e1]; unfold path; ac_rfl) rfl)
      obtain ⟨d1,z1,h1⟩ := fy.insert_one (r.trans t.symm) (t.trans w.symm)
      have m : F (U y+U v+(E x u+g)) d1 :=
        z1.move (by rw [show U y+U v+(E x u+g)=E x u+U v+(U y+g) by ac_rfl,g1]; ac_rfl) rfl
      obtain ⟨d2,z2,h2⟩ := m.insert (s.trans w.symm)
      exact ⟨_,z2.move (by ac_rfl) rfl,by omega⟩
  · have neq : x.rev≠u := by intro he; have q := congrArg S.c he; simp [r,t] at q
    have neq' : y.rev≠u := by intro he; have q := congrArg S.c he; simp [s,t] at q
    have z := congrArg (fun b : G => b.row u (some v)) e
    simp [neq,neq'] at z
    obtain ⟨a,k,z'⟩ := h.break_edge (t.trans w.symm) (by omega)
    have gh : g=E x.rev y.rev+a := cancel (e.trans (by rw [k]; ac_rfl))
    rcases z' with ⟨d,l,b'⟩|⟨c,eq,hc⟩
    · obtain ⟨m,v',s'⟩ := insert_after t w r s l
      exact ⟨_,v'.move (by rw [gh,sym u x,sym v y]) rfl,by omega⟩
    · exact ⟨_,((two_common r s t w).plus hc).move (by rw [gh,eq]; ac_rfl) rfl,by omega⟩

theorem F.step (f : F g i) (p : Move g h j) : ∃ d, F h d ∧ d≤i+j := by
  cases p with
  | add _ r s => exact f.insert (r.trans s.symm)
  | one _ r s t => exact one r s t f
  | two _ r s t w => exact two r s t w f
  | @drop a x y r s =>
    rcases f.remove (r.trans s.symm) with ⟨d,l,b⟩|⟨b,e,k⟩
    · exact ⟨_,l,by omega⟩
    · have m : P x y 1 (E x.rev y.rev) := by
        simpa using (P.pt x).cat (P.pt y).flip (by simp [r,s])
      exact ⟨_,((opened m).plus k).move (by rw [e]; unfold path; ac_rfl) rfl,by unfold fee; omega⟩
end Bicolor.Raw
