import Phase.Peel

/-! Two counts of the matching with a marked coupon. The unmarked object is recovered by projection, even when its set of possible values is initially unknown. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

theorem unpoint {α β : Type} {P : α → Prop} {Q : α → β → Prop} {n k a : Int}
    (w : Count (fun b : α × β => P b.1 ∧ Q b.1 b.2) k)
    (e : ∀x,P x → Count (Q x) a) (d : a≠0) (value : k=n*a) : Count P n := by
  obtain ⟨s,u,r⟩ := w
  obtain ⟨l,h⟩ := deduplicate (s.map Prod.fst)
  have p : Count P (l.length:Int) := by
    refine ⟨l,⟨h.distinct,?_⟩,rfl⟩
    intro x
    rw [h.covers,List.mem_map]
    constructor
    · rintro ⟨⟨x,y⟩,m,rfl⟩
      exact ((u.covers _).mp m).1
    · intro g
      obtain ⟨t,c,v⟩ := e _ g
      obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil t (by intro k;rw [k] at v;exact d v.symm)
      exact ⟨(x,y),(u.covers _).mpr ⟨g,(c.covers _).mp m⟩,rfl⟩
  have j := (p.dependent (T:=Q) e).unique ⟨s,u,r⟩
  rwa [←Int.eq_of_mul_eq_mul_right d (j.trans value)]

abbrev Pointer := Nat × Nat × Bool
def candidate (t : Nat → Tile) (l : List Nat) (h : Coupon) (z : Pointer) :=
  z.1∈l ∧ z.2.1∈l ∧ stamp t h z.1 z.2.1 z.2.2
def trueMark (t : Nat → Tile) (l : List Nat) (h : Coupon) (p : Contact) (z : Pointer) :=
  candidate t l h z ∧ tied p z.1 z.2.1 z.2.2
def restOf (l : List Nat) (z : Pointer) := (l.erase z.1).erase z.2.1

theorem candidate.removes {z : Pointer} (b : candidate t l h z) :
    l.Perm ([z.1,z.2.1]++restOf l z) := drop_two b.1 b.2.1 b.2.2.diff

theorem marked_count (n : h≠four) (v : ledgerOK t l (h::cs) q₀ c₀ p) :
    Count (trueMark t l h p) (((cs.count h : Nat):Int)+1) := by
  have e := v.2.2 h n
  rw [List.count_cons_self] at e
  have k : (marks t p h l).Nodup := v.1.nd.sublist List.filter_sublist
  have q : ∀x,x∈marks t p h l ↔ ∃z,trueMark t l h p z ∧ z.1=x := by
    intro x
    rw [mark_iff]
    constructor
    · rintro ⟨m,_,y,i,d,a⟩
      have g : y∈l := (v.1.ok (a:=(x,true)) (b:=(y,true != i)) (a true)).2.1
      exact ⟨(x,y,i),⟨⟨m,g,d⟩,a⟩,rfl⟩
    · rintro ⟨⟨x,y,i⟩,⟨⟨m,_,d⟩,e⟩,rfl⟩
      exact ⟨m,n,_,_,d,e⟩
  have e₁ : ((cs.count h : Nat):Int)+1=(marks t p h l).length := by unfold freq at e;omega
  rw [e₁]
  apply Count.transport _ k (fun x z => trueMark t l h p z ∧ z.1=x) (fun x => (q x).mp)
  · intro z; exact ⟨fun a => ⟨_,(q _).mpr ⟨_,a,rfl⟩,a,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩
  · exact fun _ _ _ _ _ a b => a.2.symm.trans b.2
  · rintro x _ ⟨i,j,b⟩ ⟨u,w,a⟩ ⟨f,rfl⟩ ⟨g,m⟩
    change u=i at m;subst u
    exact Prod.ext rfl (Prod.ext (tied.single v.1 f.2 g.2).1 (tied.single v.1 f.2 g.2).2)

def copies (h : Coupon) : Int := if h=redUnit ∨ h=blueUnit then 2 else 1
def rate (l : List Tile) (h : Coupon) :=
  (l.count (first h):Int)*(l.count (second h):Int)*copies h

theorem names_in (n : l.Nodup) (t : Nat → Tile) (k : Tile) :
    Count (fun x => x∈l ∧ t x=k) ((l.map t).count k) := by
  have m : (l.map t).count k=(l.filter (fun x => t x==k)).length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,List.count_cons,ih (List.nodup_cons.mp n).2]
      by_cases e : t x=k <;> simp [e]
  rw [m]
  exact ⟨_,⟨n.sublist List.filter_sublist,fun _ => by simp⟩,rfl⟩

theorem all_choices (h : Coupon) : Count (allowed h) (copies h) := by
  by_cases e : flex h
  · have q := (Count.unit false).union (Count.unit true) (by simp)
    rw [copies,if_pos (show h=redUnit ∨ h=blueUnit from e)]
    exact q.congr (by intro i;cases i <;> simp [allowed,e])
  · rw [copies,if_neg (show ¬(h=redUnit ∨ h=blueUnit) from e)]
    exact (Count.unit false).congr (by simp [allowed,e])

theorem candidates (n : l.Nodup) (t : Nat → Tile) (h : Coupon) :
    Count (candidate t l h) (rate (l.map t) h) := by
  rw [rate,Int.mul_assoc]
  apply ((names_in n t (first h)).times ((names_in n t (second h)).times (all_choices h))).congr
  intro z
  simp only [candidate,stamp,and_assoc,and_left_comm,and_comm]

end Bicolor.Phase.Labels
