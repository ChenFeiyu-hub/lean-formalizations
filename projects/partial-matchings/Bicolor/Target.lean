import Bicolor.Endpoint
namespace Bicolor.Raw
set_option maxHeartbeats 1600000
variable {g h t : G} {i j : Int} {x y : S}

/-- The free case is included. A red row in the final state must
    equal the original blue row, after switching both color tags. -/
def Matches (g h : G) := ∀ s : S, s.c=true → ∀ y,
    h.row s y = g.row s.rev (Option.map S.rev y)
def Reaches (g : G) (i : Int) := ∃ h, Run g h i ∧ Matches g h
def EqualRows (g : G) := ∀ s y, g.row s y=g.row s.rev (Option.map S.rev y)

theorem Run.blue (p : Run g h i) (s : S) (u : s.c=false) (w : Option S) :
    g.row s w=h.row s w := by
  induction p with
  | done => rfl
  | step e _ ih => exact (e.blue s u w).trans ih

theorem Run.degree (p : Run g h i) (s) : g.deg s=h.deg s := by
  induction p with
  | done => rfl
  | step e _ ih => exact (e.degree s).trans ih

theorem Run.hasF (p : Run g h i) (q : F g j) : ∃ k,F h k := by
  induction p generalizing j with
  | done => exact ⟨_,q⟩
  | step e _ ih =>
    obtain ⟨_,u,_⟩ := q.step e
    exact ih u

theorem F.nonneg (p : F g i) : 0≤i := by
  induction p with
  | nil => omega
  | plus _ _ x y => omega
  | opened => unfold fee;omega
  | closed => unfold ring; repeat' split; all_goals omega

theorem F.equalRows (p : F g i) (k : i=0) : EqualRows g := by
  have rr (x i : S) : x=i.rev ↔ x.rev=i := by
    constructor <;> intro e
    · rw [e,rev_rev]
    · rw [←e,rev_rev]
  induction p with
  | nil => simp [EqualRows]
  | plus p q ih jh =>
    have := p.nonneg
    have := q.nonneg
    specialize ih (by omega)
    specialize jh (by omega)
    intro x y
    rw [row_add,row_add,ih x y,jh x y]
  | @opened x y n a q =>
    have z : n=0 := by unfold fee at k;omega
    subst n
    obtain ⟨rfl,rfl⟩ := q.zero
    intro x t
    cases t <;> simp [path,rr,Nat.add_comm]
  | @closed x y n a q _ =>
    have z : n=1 := by unfold ring at k;repeat' split at k;all_goals omega
    subst n
    obtain ⟨u,b,t,_,e⟩ := q.peel
    obtain ⟨rfl,rfl⟩ := t.zero
    rw [e,add0]
    intro s v
    cases v <;> simp [rr,Nat.add_comm]

/-- There is no extra way to finish a script by satisfying only an
    aggregate count. Multiplicities of all partners must agree. -/
theorem reaches_iff (p : F g j) (s : Simple g) : Reaches g i ↔ Finishes g i := by
  constructor
  · rintro ⟨h,u,v⟩
    have z (x : S) (e : x.c=true) (y) :
        h.row x y=h.row x.rev (Option.map S.rev y) :=
      (v x e y).trans (u.blue _ (by simp [e]) _)
    refine ⟨h,u,?_⟩
    intro x y k
    cases e : x.c
    · have t := z x.rev (by simp [e]) (some y.rev)
      rw [t];simpa using k
    · exact (z x e (some y)) ▸ k
  · rintro ⟨h,u,v⟩
    obtain ⟨d,q⟩ := u.hasF p
    have eq := q.equalRows (q.zero_in ⟨0,by simp⟩ (u.simple s) v q.reg)
    exact ⟨h,u,fun x e y => (eq x y).trans (u.blue x.rev (by simp [e]) _).symm⟩

/-- An explicit finite presentation by free sockets and undirected
    same-color edges. Simple rules out self-pairings and repeated sockets. -/
inductive FiniteGraph : G → Prop where
  | zero : FiniteGraph 0
  | free (x) : FiniteGraph (U x)
  | edge {x y : S} : x.c=y.c → FiniteGraph (E x y)
  | add {a b} : FiniteGraph a → FiniteGraph b → FiniteGraph (a+b)
theorem P.finite {n} (p : P x y n g) : FiniteGraph g := by
  induction p with
  | pt => exact .zero
  | cat _ _ c ih jh => exact .add (.add ih (.edge c)) jh
theorem F.finite (p : F g i) : FiniteGraph g := by
  induction p with
  | nil => exact .zero
  | plus _ _ u v => exact .add u v
  | opened q => exact .add (.add (.free _) (.free _)) q.finite
  | closed q k => exact .add (.edge k) q.finite

theorem prefix_valid (f : F g j) (s : Simple g) (p : Run g h i) :
    FiniteGraph h ∧ Simple h ∧ (∀ x, g.deg x=h.deg x) ∧
    ∀ x : S, x.c=false → ∀ y,g.row x y=h.row x y := by
  obtain ⟨k,q⟩ := p.hasF f
  exact ⟨q.finite,p.simple s,p.degree,p.blue⟩

def ExactCost (p : Problem) (i : Int) :=
  ∃ cs, Bij p.f p.g cs ∧ Reaches (full p.f p.g cs) i

theorem raw_exact {p : Problem} (a : Analysis p) :
    Minimum (ExactCost p) id a.cut.value := by
  have e : ExactCost p = Allows p := by
    funext i
    apply propext
    constructor
    · rintro ⟨c,u,v⟩
      obtain ⟨_,g⟩ := a.read u
      exact ⟨c,u,(reaches_iff g (u.simple p.distinct)).mp v⟩
    · rintro ⟨c,u,v⟩
      obtain ⟨_,g⟩ := a.read u
      exact ⟨c,u,(reaches_iff g (u.simple p.distinct)).mpr v⟩
  rw [e]
  exact raw_minimum a

theorem endpoint_exact (p : Problem) :
    let x := (study p).cut
    Minimum (ExactCost p) id (x.D0+x.r-x.h+A x.a x.b x.m+x.c) :=
  raw_exact _
end Bicolor.Raw
