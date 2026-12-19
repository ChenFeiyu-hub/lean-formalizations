import Bicolor.Minimum
namespace Bicolor.Raw
set_option maxHeartbeats 1500000

structure S where
  c : Bool
  id : Nat
  deriving Repr,DecidableEq
def S.rev (x : S) : S := ⟨!x.c,x.id⟩
@[simp] theorem rev_rev (x : S) : x.rev.rev=x := by simp [S.rev]
@[simp] theorem rev_color (x : S) : x.rev.c= !x.c := rfl
@[simp] theorem rev_id (x : S) : x.rev.id=x.id := rfl

/-- An undirected bond has two directed rows. The empty entry is an
    exposed socket. deg counts occurrences, including the empty entries. -/
structure G where
  row : S → Option S → Nat
  deg : S → Nat
instance : Add G := ⟨fun a b => ⟨fun x y => a.row x y + b.row x y,fun x => a.deg x+b.deg x⟩⟩
instance : Zero G := ⟨⟨fun _ _ => 0,fun _ => 0⟩⟩
@[simp] theorem row_add (a b : G) (x y) : (a+b).row x y=a.row x y+b.row x y := rfl
@[simp] theorem deg_add (a b : G) (x) : (a+b).deg x=a.deg x+b.deg x := rfl
@[simp] theorem row_zero (x y) : (0:G).row x y=0 := rfl
@[simp] theorem deg_zero (x) : (0:G).deg x=0 := rfl
theorem ext {a b : G} (w : ∀ x y, a.row x y=b.row x y) (v : ∀ x, a.deg x=b.deg x) : a=b := by
  cases a; cases b
  congr 1
  · funext x y; exact w x y
  · funext x; exact v x

instance : Std.Associative (α:=G) (· + ·) :=
  ⟨fun _ _ _ => by apply ext <;> intros <;> simp [Nat.add_assoc]⟩
instance : Std.Commutative (α:=G) (· + ·) :=
  ⟨fun _ _ => by apply ext <;> intros <;> simp [Nat.add_comm]⟩
@[simp] theorem add0 (x : G) : x+0=x := by apply ext <;> intros <;> simp
@[simp] theorem zeroAdd (x : G) : 0+x=x := by apply ext <;> intros <;> simp
theorem ga (x y z : G) : x+y+z=x+(y+z) := by ac_rfl
theorem gc (x y : G) : x+y=y+x := by ac_rfl
theorem cancel {a b t : G} (e : t+a=t+b) : a=b := by
  apply ext
  · intro i j
    exact Nat.add_left_cancel (congrArg (fun (x : G) => x.row i j) e : t.row i j+a.row i j=t.row i j+b.row i j)
  · intro i
    exact Nat.add_left_cancel (congrArg (fun (x : G) => x.deg i) e : t.deg i+a.deg i=t.deg i+b.deg i)
noncomputable def atRow (x : S) (y : Option S) : G :=
  ⟨fun i j => if x=i ∧ y=j then 1 else 0, fun i => if x=i then 1 else 0⟩
noncomputable def U (x : S) := atRow x none
noncomputable def E (x y : S) := atRow x (some y)+atRow y (some x)
theorem sym (x y : S) : E x y=E y x := gc _ _
@[simp] theorem hu (x i : S) : (U x).row i none = if x=i then 1 else 0 := by simp [U,atRow]
@[simp] theorem he (x y i : S) : (E x y).row i none = 0 := by simp [E,atRow]
@[simp] theorem bu (x i j : S) : (U x).row i (some j) = 0 := by simp [U,atRow]
@[simp] theorem be (x y i j : S) : (E x y).row i (some j) =
    (if x=i ∧ y=j then 1 else 0)+(if y=i ∧ x=j then 1 else 0) := by simp [E,atRow]
@[simp] theorem du (x i : S) : (U x).deg i = if x=i then 1 else 0 := rfl
@[simp] theorem de (x y i : S) : (E x y).deg i =
    (if x=i then 1 else 0)+(if y=i then 1 else 0) := rfl
def Simple (g : G) := ∀ i, g.deg i ≤ 1
def Solved (g : G) := ∀ i j, 0 < g.row i (some j) → 0 < g.row i.rev (some j.rev)
theorem Solved.add {g h : G} (u : Solved g) (v : Solved h) : Solved (g+h) := by
  intro x y w
  have := u x y
  have := v x y
  simp only [row_add] at *
  omega
theorem common (x y : S) : Solved (E x y + E x.rev y.rev) := by
  intro i j h
  simp [be] at *
  have r (x i : S) : x=i.rev ↔ x.rev=i := by
    constructor <;> intro e
    · rw [e,rev_rev]
    · rw [←e,rev_rev]
  simp only [r,rev_rev]
  omega

/-- P uses only actual edges internally. Its two missing sockets
    can be bound later, or exposed as U. n counts internal edges. -/
inductive P : S → S → Nat → G → Prop where
  | pt (x) : P x x.rev 0 0
  | cat {x u v y i j a b} : P x u i a → P v y j b → u.c=v.c →
      P x y (i+j+1) (a+E u v+b)

namespace P
variable {x y u v : S} {g h : G} {i j : Nat}

theorem flip (p : P x y i g) : P y x i g := by
  induction p with
  | pt x => simpa using pt x.rev
  | @cat x u v y i j a b _ _ k l r =>
    rw [show i+j+1=j+i+1 by omega,show a+E u v+b=b+E v u+a by rw [sym u v]; ac_rfl]
    exact cat r l k.symm

theorem parity (p : P x y i g) : i%2=if x.c=y.c then 1 else 0 := by
  induction p with
  | pt x => simp
  | @cat x u v y i j a b _ _ k l r =>
    rw [←k] at r
    cases xx : x.c <;> cases yy : y.c <;> cases uu : u.c <;> simp [xx,yy,uu] at * <;> omega

theorem noU (p : P x y i g) (t : S) : g.row t none=0 := by
  induction p <;> simp_all

theorem zero (p : P x y 0 g) : y=x.rev ∧ g=0 := by cases p; exact ⟨rfl,rfl⟩

theorem peel (p : P x y (i+1) g) :
    ∃ z a, P z y i a ∧ x.rev.c=z.c ∧ g=E x.rev z+a := by
  generalize hn : i+1 = n at p
  induction p generalizing i with
  | pt => omega
  | @cat x u v y j k a b l r e ih _ =>
    cases j with
    | zero =>
      obtain ⟨rfl,rfl⟩ := l.zero
      have : i=k := by omega
      subst i
      exact ⟨_,_,r,e,by simp⟩
    | succ j =>
      obtain ⟨z,t,p,q,f⟩ := ih (i:=j) rfl
      rw [show i=j+k+1 by omega]
      exact ⟨_,_,cat p r e,q,by rw [f]; ac_rfl⟩

theorem cut (p : P x y i g) (w : 0 < g.row u (some v)) :
    ∃ s t j k a b, P x s j a ∧ P t y k b ∧
      ((s=u ∧ t=v) ∨ (s=v ∧ t=u)) ∧ i=j+k+1 ∧ g=a+E s t+b := by
  induction p with
  | pt => simp at w
  | @cat x m n y j k a b l r e ih jh =>
    simp only [row_add] at w
    by_cases h : 0 < a.row u (some v)
    · obtain ⟨s,t,i,d,c,f,p,q,z,w1,w2⟩ := ih h
      exact ⟨_,_,_,_,_,_,p,cat q r e,z,by omega,by rw [w2]; ac_rfl⟩
    by_cases h' : 0 < b.row u (some v)
    · obtain ⟨s,t,i,d,c,f,p,q,z,w1,w2⟩ := jh h'
      exact ⟨_,_,_,_,_,_,cat l p e,q,z,by omega,by rw [w2]; ac_rfl⟩
    have pos : 0 < (E m n).row u (some v) := by omega
    refine ⟨m,n,j,k,a,b,l,r,?_,rfl,rfl⟩
    simp only [be] at pos
    split at pos
    · exact Or.inl (by assumption)
    split at pos
    · right; exact And.symm (by assumption)
    · omega
end P
end Bicolor.Raw
