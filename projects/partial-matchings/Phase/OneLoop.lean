import Phase.FixedEnds

/-! Insert or remove one forced circuit on the same names. The singleton has a unique physical matching and its actual contribution is direct. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

def oneLoop (x : Nat) : Contact := fun a i b j => a=x ∧ b=x ∧ j=(!i)
def force (t : Nat → Tile) (l : List Nat) := ∀ x∈l,keep (t x)=false
theorem alone (d : keep (t x)=false) :
    ∃ c,face t (x,true)=pin true c ∧ face t (x,false)=pin false c ∧
      direct [t x]=Score.circle (mass [t x]) := by
  unfold face
  generalize t x=y at *
  match y with
  | across c 0 => exact ⟨c,rfl,rfl,rfl⟩
  | across c 1 => exact ⟨c,rfl,rfl,rfl⟩
  | across c (n+2) | plain _ | skew _ _ => contradiction

theorem one_fit (d : keep (t x)=false) : Fit t [x] (oneLoop x) := by
  obtain ⟨c,u,v,_⟩ := alone d
  refine ⟨by simp,?_,?_,?_,?_⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ ⟨m,n,k⟩
    exact ⟨n,m,by simp only at k ⊢;simp [k]⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ ⟨m,n,k⟩
    change a=x at m;change b=x at n;change j=(!i) at k
    subst a;subst b;subst j
    cases i
    · exact ⟨.head _,.head _,_,_,v,u⟩
    · exact ⟨.head _,.head _,_,_,u,v⟩
  · intro a s c h _
    exact ⟨(x,!a.2),List.mem_singleton.mp h,rfl,rfl⟩
  · intro a b c e f
    exact Prod.ext (e.2.1.trans f.2.1.symm) (e.2.2.trans f.2.2.symm)

theorem one_inside (h : Fit t l p) (e : p x false x true) :
    inside p [x] ∧ cut p [x]=oneLoop x := by
  have m : ∀ i,p x i x (!i) := by
    intro i;cases i
    · exact e
    · exact h.flip (a:=(x,false)) (b:=(x,true)) e
  have v : ∀ i b,edge p (x,i) b → b=(x,!i) := fun i b y => h.one y (m i)
  constructor
  · rintro ⟨a,i⟩ b k r
    have w : a=x := List.mem_singleton.mp k
    subst a;rw [v _ _ r];exact .head _
  · funext a i b j
    apply propext
    constructor
    · rintro ⟨k,u⟩
      have w := List.mem_singleton.mp k;subst a
      exact ⟨rfl,Prod.mk.inj (v _ (b,j) u)⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨.head _,m _⟩

theorem one_scheme (d : keep (t x)=false) :
    Scheme t (oneLoop x) [x] (direct [t x]) := by
  obtain ⟨_,_,_,g⟩ := alone d
  rw [g]
  exact .ring (.atom x true) ⟨rfl,rfl,rfl⟩

theorem one_price (h : Scheme t (oneLoop x) l u) (e : l=[x]) (d : keep (t x)=false) :
    u=direct [t x] := by
  induction h with
  | nil => cases e
  | line k v =>
    obtain ⟨_,a,b,_⟩ := alone d
    obtain ⟨i,rfl,rfl⟩ := k.one_piece e
    cases i <;> simp_all
  | ring =>
    obtain ⟨_,_,_,q⟩ := alone d
    rw [e];exact q.symm
  | perm p _ ih => exact ih (List.perm_singleton.mp (by rwa [←e]))
  | @add l r u v h g i j =>
    have k := congrArg List.length e
    rw [List.length_append,List.length_cons,List.length_nil] at k
    by_cases z : l=[]
    · rw [h.empty z,Score.zero_add];exact j (by simpa [z] using e)
    · have m : r=[] := List.eq_nil_of_length_eq_zero (by
        have s : l.length≠0 := fun q => z (List.eq_nil_of_length_eq_zero q)
        omega)
      rw [g.empty m,Score.add_zero];exact i (by simpa [m] using e)

end Bicolor.Phase.Labels
