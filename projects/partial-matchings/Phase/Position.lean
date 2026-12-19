import Phase.Limit

/-! Passing from positions in an arbitrary fragment list to the board counted by the determinant theorem. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {z₀ : List Tile}

def imbalanceAt (c : Bool) (a : Raw.Tip) := site a true c-site a false c

theorem delta_ends {l : List Tile} {a b : Raw.Tip} (k : Trail l a b) (c : Bool) :
    quota l true c-quota l false c=imbalanceAt c a+imbalanceAt c b := by
  induction k with
  | leaf | inv => simp [quota,sockets,total,imbalanceAt];omega
  | perm d _ ih => unfold quota;rw [←total_perm _ d,←total_perm _ d];exact ih
  | @cat a b s i l r _ _ x y =>
    unfold quota at *
    rw [total_append,total_append]
    cases s <;> simp [imbalanceAt,site] at x y ⊢ <;> omega

theorem conserved {l : List Tile} {a b : Bool} : Trail l (free a) (free b) → evenSides l := by
  intro k c
  have := delta_ends k c
  simp [imbalanceAt,site] at this;omega

theorem trace_even {l : List Tile} (h : Trace l u) : evenSides l := by
  induction h with
  | nil => exact fun _ => rfl
  | line k => exact conserved k
  | ring e =>
    obtain ⟨s,c,k⟩ := e
    intro d
    have v := delta_ends k d
    cases s <;> simp [imbalanceAt,site] at v <;> omega
  | perm d _ ih =>
    intro c;unfold quota;rw [←total_perm _ d,←total_perm _ d];exact ih c
  | add _ _ x y =>
    intro c
    have a := x c
    have b := y c
    unfold quota at *
    rw [total_append,total_append,a,b]

theorem paired_iff (x y : Raw.Tip) :
    (∃s c,x=pin s c ∧ y=pin (!s) c) ↔
      ∃ v,address x=some v ∧ address y=some (opposite v) := by
  cases x with
  | free => simp [address]
  | pin s c =>
    cases y with
    | free => simp [address]
    | pin r d => cases s <;> cases c <;> cases r <;> cases d <;> simp [address,opposite]

theorem step_iff (x : Raw.Tip) :
    (∃s c,x=pin s c) ↔ ∃ v,address x=some v := by
  cases x with
  | free => simp [address]
  | pin s c => cases s <;> cases c <;> simp [address]

theorem fit_board (l : List Tile) :
    Fit (tiles l) (board l).ids p ↔ (board l).Perfect p := by
  constructor
  · intro w
    refine ⟨fun x i y j e => w.flip (a:=(x,i)) (b:=(y,j)) e,?_,?_,?_⟩
    · intro x i y j e
      obtain ⟨z,k,g⟩ := w.ok (a:=(x,i)) (b:=(y,j)) e
      exact ⟨z,k,(paired_iff _ _).mp g⟩
    · intro x m i v k
      obtain ⟨s,c,e⟩ := (step_iff (face (tiles l) (x,i))).mpr ⟨v,k⟩
      obtain ⟨⟨y,j⟩,q⟩ := w.hit m e
      exact ⟨_,_,q⟩
    · intro x i y j z k e m
      have u := w.one (a:=(x,i)) (b:=(y,j)) (c:=(z,k)) e m
      exact Prod.mk.inj u
  · intro w
    refine ⟨(board l).unique,fun {a b} e => w.sym _ _ _ _ e,?_,?_,?_⟩
    · intro a b e
      obtain ⟨u,v,m⟩ := w.valid _ _ _ _ e
      exact ⟨u,v,(paired_iff _ _).mpr m⟩
    · intro a s c m v
      obtain ⟨u,e⟩ := (step_iff (face (tiles l) a)).mp ⟨s,c,v⟩
      obtain ⟨y,j,k⟩ := w.total a.1 m a.2 u e
      exact ⟨(y,j),k⟩
    · intro a b c e m
      obtain ⟨u,v⟩ := w.once _ _ _ _ _ _ e m
      exact Prod.ext u v

theorem place {l : List Tile} {z : Nat} (e : anchor l=some z) :
    z∈(board l).ids ∧ no_free (tiles l) (board l).ids := by
  unfold anchor at e;split at e
  next k =>
    have g : z=0 := (Option.some.inj e).symm
    constructor
    · subst z;cases l with
      | nil => simp [tips,loops,bridges,total] at k
      | cons => exact .head _
    · intro a m i w
      have r : tiles l a.1∈l := by
        have u := List.mem_map_of_mem (f:=tiles l) m
        rwa [recover] at u
      obtain ⟨v,h⟩ := no_tail k.1 k.2.1 _ r a.2
      change address (face (tiles l) a)=some v at h
      rw [w] at h;cases h
  next => cases e

theorem nonnegQ (l : List Tile) : 0≤oddMin l := by
  unfold oddMin Bicolor.q q2 mag
  omega
theorem nonnegC (l : List Tile) : 0≤closedCount l := by
  unfold closedCount circles island
  repeat' split
  all_goals omega

end Bicolor.Phase.Labels
