import Bicolor.Eight
namespace Bicolor.Raw
set_option maxHeartbeats 1500000

/-- Plain finite data. Marking is meaningful on unused sockets only. -/
structure SideList where
  vertices : List Nat
  edges : List Edge
  mark : S → Bool

def allSockets : List Nat → List S
  | [] => []
  | i::l => ⟨true,i⟩::⟨false,i⟩::allSockets l

def occupied : List Edge → List S
  | [] => []
  | q::es => q.atSide true::q.atSide false::occupied es

/-- Remove each occupied socket exactly once. -/
def unused (pool : List S) : List S → List S
  | [] => pool
  | x::l => unused (pool.erase x) l

theorem unused_perm (pool used : List S)
    (h : ∀ s,used.count s≤pool.count s) :
    pool.Perm (used++unused pool used) := by
  induction used generalizing pool with
  | nil => exact .refl _
  | cons x l ih =>
    have m : x ∈ pool := List.count_pos_iff.mp (by have := h x; simp at this; omega)
    have pe := List.perm_cons_erase m
    apply pe.trans
    apply List.Perm.cons
    exact ih _ (by intro k;specialize h k;rw [pe.count_eq,List.count_cons,List.count_cons] at h;omega)

theorem slots_holes (l) : holes (occupied l)=slots l := by
  induction l <;> simp [occupied,holes,slots,Edge.posts, *,ga]
theorem dots_holes (l) : holes (allSockets l)=dots l := by
  induction l <;> simp [allSockets,holes,dots, *,ga]

namespace SideList
def valid (a : SideList) := ∀ x, (occupied a.edges).count x ≤ (allSockets a.vertices).count x
def loose (a : SideList) := unused (allSockets a.vertices) (occupied a.edges)
def boundary (a : SideList) := a.loose.filter a.mark

noncomputable def input (a : SideList) (h : a.valid) : Input where
  vertices := a.vertices
  inside := a.edges
  loose := a.loose
  selected := a.mark
  cover := by
    have e := hole_perm (unused_perm _ _ h)
    rw [holes_app,slots_holes,dots_holes] at e
    exact e.symm

theorem unique_loose (a : SideList) (v : Input) (hv : v.vertices=a.vertices)
    (he : v.inside=a.edges) (h : a.valid) : v.loose.Perm a.loose := by
  have w := v.cover
  rw [hv,he] at w
  have t : slots a.edges+holes a.loose=dots a.vertices := (a.input h).cover
  have u := cancel (w.trans t.symm)
  exact List.perm_iff_count.mpr (fun x => by rw [←holes_row,←holes_row,u])
end SideList

noncomputable def fromLists (a b : SideList) (va : a.valid) (vb : b.valid)
    (h : (a.vertices++b.vertices).Nodup)
    (balance : ∀ c,countNames c a.boundary=countNames c b.boundary) : Problem :=
  ⟨a.input va,b.input vb,separate_of_nodup _ _ h,balance⟩

/-- The statement mentions only two ordinary edge lists, validity of
    the matchings, distinct names and equal numbers of R and B ports.
    The graph constructed below includes the unused nonboundary sockets. -/
theorem from_edge_lists (a b : SideList) (va : a.valid) (vb : b.valid)
    (h : (a.vertices++b.vertices).Nodup)
    (balance : ∀ c,countNames c a.boundary=countNames c b.boundary) :
    let p := fromLists a b va vb h balance
    let x := (study p).cut
    Minimum (fun i => ∃ cs : List Edge,
      (ends cs true).Perm a.boundary ∧ (ends cs false).Perm b.boundary ∧
      Reaches (full p.f p.g cs) i) id (x.D0+x.r-x.h+A x.a x.b x.m+x.c) := by
  let p := fromLists a b va vb h balance
  have k := endpoint_exact p
  obtain ⟨u,d,⟨cs,⟨m,n⟩,r⟩,e⟩ := k
  exact ⟨fun _ ⟨_,t,s,v⟩ => u _ ⟨_,⟨t,s⟩,v⟩,d,⟨cs,m,n,r⟩,e⟩

theorem exact_B2_endpoint (p : Problem) :
    let x := (study p).cut
    Minimum (ExactCost p) id x.B2 ↔ x.c=0 ∧ min x.a x.b ≤ x.m := by
  let x := (study p).cut
  have u := raw_exact (study p)
  apply Iff.trans (b:=x.value=x.B2)
  · constructor
    · intro v
      obtain ⟨i,k,a⟩ := u.2
      obtain ⟨j,l,b⟩ := v.2
      have hi : x.value≤j := u.1 _ l
      have hj : x.B2≤i := v.1 _ k
      change i=x.value at a
      change j=x.B2 at b
      omega
    · intro e
      rw [←e]
      exact u
  exact x.exact_B2 x.m0

theorem internal_exact {p : Problem} (a : Analysis p) :
    Minimum (Reaches p.f.graph) id a.a.fee0 ∧ Minimum (Reaches p.g.graph) id a.b.fee0 := by
  obtain s := p.distinct
  constructor
  · apply a.a.result.exact
    intro x
    have v := s x
    rw [p.f.degree];simp only [deg_add] at v;omega
  · apply a.b.result.exact
    intro x
    have v := s x
    rw [p.g.degree];simp only [deg_add] at v;omega

/-- One theorem packages the original endpoint statement, optimal
    witness, both correction terms, and the exact internal base prices. -/
theorem theorem_one (p : Problem) :
    let a := study p
    let x := a.cut
    Minimum (Reaches p.f.graph) id a.a.fee0 ∧
    Minimum (Reaches p.g.graph) id a.b.fee0 ∧ x.D0=a.a.fee0+a.b.fee0 ∧
    Minimum (ExactCost p) id (x.D0+x.r-x.h+A x.a x.b x.m+x.c) ∧
    Minimum (ExactCost p) id (x.B2+x.c+deficit x.a x.b x.m) ∧
    (x.c=0 ∨ deficit x.a x.b x.m=0) ∧
    (Minimum (ExactCost p) id x.B2 ↔ x.c=0 ∧ min x.a x.b ≤ x.m) ∧
    ∃ (y : Completion x) (cs : List Edge), y.s=canonical x ∧ y.cost=x.value ∧
      Bij p.f p.g cs ∧ Minimum (Reaches (full p.f p.g cs)) id y.cost := by
  let a := study p
  let x := a.cut
  refine ⟨(internal_exact a).1,(internal_exact a).2,rfl,endpoint_exact p,?_,
    x.disjoint x.m0,exact_B2_endpoint p,a.representative⟩
  rw [←x.two_corrections x.m0]
  exact raw_exact a
end Bicolor.Raw
