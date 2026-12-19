import Phase.Rootless

/-! The determinant times the local factorials has the very same
recursion as schedules of labelled arcs. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node
open Routing
variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v w : Node}

def fac : Nat → Int
  | 0 => 1
  | n+1 => (↑n+1)*fac n

def factor (n : Nat) : Int := if n=1 then 1 else (n:Int)-1

def mass (l : Edges) : Int :=
  fac (degree rf l-1)*fac (degree rg l-1)*fac (degree bf l-1)*fac (degree bg l-1)

def weight (l : Edges) : Int := det (lap l)*mass l

theorem fac_step (n : Nat) : fac n=factor (n+1)*fac (n-1) := by
  cases n with
  | zero => decide
  | succ n => simp [fac,factor]

theorem mass_step (h : e∈l) :
    mass l=factor (degree e.src l)*mass (l.erase e) := by
  have p (i : Node) : fac (degree i l-1)=
      (if e.src=i then factor (degree e.src l) else 1)*fac (degree i (l.erase e)-1) := by
    by_cases t : e.src=i
    · subst i
      rw [if_pos rfl,degree_erase h,if_pos rfl,Nat.add_sub_cancel]
      exact fac_step _
    · simp [degree_erase h i,t]
  unfold mass
  rw [p rf,p rg,p bf,p bg]
  cases t : e.src <;> simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem add_up (x y : Edge → Int) (b d m : Int) (s : Edges)
    (p : ∀ a∈s,d*x a+y a*m=b) :
    d*total x s+total y s*m=(s.length:Int)*b := by
  induction s with
  | nil => simp [total]
  | cons a s ih =>
    have g := ih (fun z t => p z (.tail _ t))
    have f := p a (.head _)
    rw [total,total,Int.mul_add,Int.add_mul,List.length_cons]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem total_single (x : Edge → Int) (b : Int) (s : Edges) (d : s.length=1)
    (p : ∀ a∈s,x a=b) : total x s=b := by
  cases s with
  | nil => simp at d
  | cons a s =>
    have t : s=[] := by simpa using d
    subst s;rw [total,p _ (.head _),total,Int.add_zero]

theorem weight_step (h : balanced (u::q) l) :
    total (fun e => weight (l.erase e)) (row u.2 l)=weight l := by
  have live := h.busy
  by_cases d : degree u.2 l=1
  · apply total_single _ _ _ d
    intro a p
    obtain ⟨k,t⟩ := row_iff.mp p
    have w := mass_step k
    rw [t,d,show factor 1=1 by decide,Int.one_mul] at w
    rw [weight,unit_case h d p,←w,weight]
  let r := factor (degree u.2 l)
  have nz : r≠0 := by simp [r,factor,d];omega
  let y := fun a => det (put (lap l) u.2 (contribution a))
  have p (a : Edge) (t : a∈row u.2 l) :
      r*weight (l.erase a)+y a*mass l=weight l := by
    obtain ⟨k,s⟩ := row_iff.mp t
    have z := mass_step k
    rw [s] at z
    have b := branching k (by rw [s];omega)
    rw [s] at b
    have j : r*weight (l.erase a)=det (lap (l.erase a))*mass l := by
      rw [weight,z];unfold r;ac_rfl
    rw [j,←Int.add_mul,weight,b]
  have b := add_up _ _ _ _ _ _ p
  have a : active l u.2=true := by simp [active,live]
  have c : sigma (row u.2 l)=lap l u.2 := by simp [lap,a]
  have j : total y (row u.2 l)=det (lap l) := by
    unfold y;rw [sigma_det,c,put_same]
  rw [j,←show degree u.2 l=(row u.2 l).length from rfl,←weight] at b
  have t : (degree u.2 l:Int)=r+1 := by unfold r factor;rw [if_neg d];omega
  rw [t,Int.add_mul,Int.one_mul] at b
  exact Int.eq_of_mul_eq_mul_left nz (by omega)

theorem weight_nil : weight []=1 := by
  have t : lap []=diag := by funext i; rfl
  rw [weight,t,det_diag]
  decide

end Bicolor.Phase.Directed
