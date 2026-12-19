import Bicolor.Bridge
namespace Bicolor.Raw
open Routing
set_option maxHeartbeats 1500000

/-- An edge has one color and two endpoint labels. The same structure
    records an F-to-G entry of a pair of bijections. -/
structure Edge where
  red : Bool
  a : Nat
  b : Nat
  deriving Repr,DecidableEq
def Edge.atSide (q : Edge) (s : Bool) : S := ⟨q.red,if s then q.a else q.b⟩
noncomputable def Edge.edge (q : Edge) := E (q.atSide true) (q.atSide false)
noncomputable def Edge.posts (q : Edge) := U (q.atSide true)+U (q.atSide false)

noncomputable def holes : List S → G
  | [] => 0
  | x::l => U x+holes l
noncomputable def bonds : List Edge → G
  | [] => 0
  | x::l => x.edge+bonds l
noncomputable def slots : List Edge → G
  | [] => 0
  | x::l => x.posts+slots l
noncomputable def dots : List Nat → G
  | [] => 0
  | i::l => U ⟨true,i⟩+U ⟨false,i⟩+dots l

def ends (c : List Edge) (s : Bool) := c.map (fun x => x.atSide s)
theorem bonds_app (l r) : bonds (l++r)=bonds l+bonds r := by
  induction l <;> simp [bonds, *,ga]
theorem holes_app (l r) : holes (l++r)=holes l+holes r := by
  induction l <;> simp [holes, *,ga]
theorem holes_row (l : List S) (x : S) : (holes l).row x none=l.count x := by
  induction l <;> simp [holes,List.count_cons, *,Nat.add_comm]
theorem hole_perm {l r : List S} (p : l.Perm r) : holes l=holes r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [holes,ih]
  | swap => simp only [holes];ac_rfl
  | trans _ _ i j => exact i.trans j

theorem bonds_degree (l : List Edge) (x : S) :
    (bonds l).deg x=(holes (ends l true)).deg x+(holes (ends l false)).deg x := by
  induction l with
  | nil => rfl
  | cons a b ih =>
    simp only [bonds,Edge.edge,ends,List.map_cons,holes,deg_add,de,du] at *
    omega
theorem slots_degree (l : List Edge) (x : S) :
    (bonds l).deg x=(slots l).deg x := by
  induction l <;> simp [bonds,slots,Edge.edge,Edge.posts, *]

theorem dots_price (l) : F (dots l) 0 := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have w := F.opened (P.pt ⟨true,a⟩)
    exact (w.plus ih).move (by simp [path,dots,S.rev]) rfl

theorem make_graph (es : List Edge) (g : G) (i) (p : F (slots es+g) i) :
    ∃ j,F (bonds es+g) j := by
  induction es generalizing i g with
  | nil => exact ⟨_,p⟩
  | cons a es ih =>
    have u := p.move (h:=slots es+(a.posts+g)) (by rw [slots];ac_rfl) rfl
    obtain ⟨j,y⟩ := ih _ _ u
    have v := y.move (h:=a.posts+(bonds es+g)) (by ac_rfl) rfl
    obtain ⟨k,t,_⟩ := F.insert v (x:=a.atSide true) (y:=a.atSide false) rfl
    exact ⟨k,t.move (by rw [bonds,Edge.edge];ac_rfl) rfl⟩

/-- The loose list contains every socket not occupied internally.
    selected may mark any subset of these sockets. -/
structure Input where
  vertices : List Nat
  inside : List Edge
  loose : List S
  selected : S → Bool
  cover : slots inside+holes loose=dots vertices

namespace Input
noncomputable def graph (f : Input) := bonds f.inside+holes f.loose
def boundary (f : Input) := f.loose.filter f.selected
noncomputable def core (f : Input) := bonds f.inside+holes (f.loose.filter (fun x => !(f.selected x)))
theorem parts (f : Input) : f.graph=f.core+holes f.boundary := by
  have h (l : List S) : holes l =
      holes (l.filter (fun x => !(f.selected x)))+holes (l.filter f.selected) := by
    induction l with
    | nil => simp [holes]
    | cons x l ih =>
      cases e : f.selected x <;> simp [holes,e,ih] <;> ac_rfl
  unfold graph core boundary
  rw [h f.loose,ga]
theorem decompose (f : Input) : ∃ i, F f.graph i :=
  make_graph f.inside (holes f.loose) 0 (by rw [f.cover]; exact dots_price _)
theorem degree (f : Input) (x : S) : f.graph.deg x=(dots f.vertices).deg x := by
  rw [←f.cover,graph,deg_add,deg_add,slots_degree]
end Input

def Bij (f g : Input) (c : List Edge) :=
  (ends c true).Perm f.boundary ∧ (ends c false).Perm g.boundary
noncomputable def full (f g : Input) (c : List Edge) := f.core+g.core+bonds c

/-- Label distinctness includes the disjointness of the two faces. -/
def Separate (f g : Input) := Simple (dots f.vertices+dots g.vertices)
theorem Bij.simple {f g : Input} {c} (p : Bij f g c) (s : Separate f g) :
    Simple (full f g c) := by
  intro i
  have v := s i
  rw [deg_add,←f.degree,←g.degree,f.parts,g.parts] at v
  simp only [full,deg_add,bonds_degree,hole_perm p.1,hole_perm p.2] at *
  omega

theorem Sew.bonds_out {a b} (p : Sew a b) :
    ∃ cs : List Edge, b.body=a.body+bonds cs ∧
    ∀ s, a.ports s=holes (ends cs s)+b.ports s := by
  induction p with
  | stay => exact ⟨[],by simp [bonds],by simp [ends,holes]⟩
  | @stitch s x y k =>
    rcases x with ⟨c,i⟩
    rcases y with ⟨d,j⟩
    change c=d at k
    subst d
    cases s
    · refine ⟨[⟨c,j,i⟩],?_,?_⟩
      · simp [post,joint,solid,bonds,Edge.edge,Edge.atSide,sym]
      · intro b;cases b <;> simp [post,joint,solid,ends,holes,Edge.atSide]
    · refine ⟨[⟨c,i,j⟩],?_,?_⟩
      · simp [post,joint,solid,bonds,Edge.edge,Edge.atSide]
      · intro b;cases b <;> simp [post,joint,solid,ends,holes,Edge.atSide]
  | beside _ _ ih jh =>
    obtain ⟨cs,k,u⟩ := ih
    obtain ⟨ds,m,v⟩ := jh
    exact ⟨cs++ds,by rw [db,db,k,m,bonds_app];ac_rfl,
      by intro s;rw [dp,dp,u,v];unfold ends;rw [List.map_append,holes_app]; ac_rfl⟩
  | seq _ _ ih jh =>
    obtain ⟨cs,k,u⟩ := ih
    obtain ⟨ds,m,v⟩ := jh
    exact ⟨cs++ds,by rw [m,k,bonds_app,ga],
      by intro s;rw [u,v];unfold ends;rw [List.map_append,holes_app,ga]⟩

theorem Sew.out {f g : Input} {a b : D} (p : Sew a b) (e : Empty b)
    (u : a.ports true=holes f.boundary) (v : a.ports false=holes g.boundary) :
    ∃ cs, Bij f g cs ∧ b.body=a.body+bonds cs := by
  obtain ⟨cs,h,k⟩ := p.bonds_out
  refine ⟨cs,⟨?_,?_⟩,h⟩
  · apply List.perm_iff_count.mpr
    intro x
    have t := congrArg (fun g => g.row x none) (u.symm.trans (k true))
    simpa [holes_row,e true x] using t.symm
  · apply List.perm_iff_count.mpr
    intro x
    have t := congrArg (fun g => g.row x none) (v.symm.trans (k false))
    simpa [holes_row,e false x] using t.symm

theorem Sew.ofBonds (cs : List Edge) (a : D)
    (u : a.ports true=holes (ends cs true)) (v : a.ports false=holes (ends cs false)) :
    ∃ b, Sew a b ∧ Empty b ∧ b.body=a.body+bonds cs := by
  induction cs generalizing a with
  | nil => exact ⟨a,.stay _,fun s x=>by cases s <;>simp [u,v,ends,holes],by simp [bonds]⟩
  | cons q cs ih =>
    let t : D := ⟨a.body,fun s => holes (ends cs s),a.w-3⟩
    have eq : a=post true (q.atSide true)+post false (q.atSide false)+t := by
      apply dex
      · simp [t,post]
      · intro s; cases s <;> simp [v,u,t,post,ends,holes]
      · simp [t,post];omega
    obtain ⟨b,h,k,m⟩ := ih t rfl rfl
    exact ⟨_,((Sew.stitch true (show (q.atSide true).c=(q.atSide false).c from rfl)).beside h).move
      eq.symm rfl,fun s x=>by simp [joint,solid,k s x],by rw [db,m,bonds];simp [joint,t,solid,Edge.edge]; ac_rfl⟩
end Bicolor.Raw
