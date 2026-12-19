import Bicolor.Boundary
import Bicolor.Accounting
namespace Bicolor.Raw
open Routing Tip Edits
set_option maxHeartbeats 1600000

/-- Physical decomposition with the entire alternating spectrum kept. -/
inductive Parts : G → State → Prop where
  | nil : Parts 0 []
  | line {x y n g} : P x y n g → Parts (path x y g) [.P n]
  | cycle {x y k g} : P x y (2*k+1) g → x.c=y.c → Parts (E x y+g) [.C k]
  | plus {g h u v} : Parts g u → Parts h v → Parts (g+h) (u++v)

/-- Trace of the vertex counts in each actual component. A path of
    n edges uses n+1 vertices, a cycle C k uses 2*k+2 vertices. -/
inductive Shape : List K → State → Prop where
  | nil : Shape [] []
  | line {l a b} {n : Nat} : Trail l (free a) (free b) → mass l=n+1 →
      ((n:Int)%2=ov a b) → Shape l [.P n]
  | cycle {l} {k : Nat} : Circle l → mass l=2*(k:Int)+2 → Shape l [.C k]
  | plus {l r a b} : Shape l a → Shape r b → Shape (l++r) (a++b)
  | perm {l r : List K} {a} : l.Perm r → Shape l a → Shape r a

variable {l r : List K} {a b : State} {d : D} {g : G} {i : Int} {x y : S} {n : Nat}
theorem cost_ring (k : Nat) : ring (2*k+1)=price (.C k) := by
  simp only [ring,price]
  repeat' split
  all_goals omega
theorem Parts.price (p : Parts g a) : F g (phi a) := by
  induction p with
  | nil => exact .nil
  | line h => simp [phi,total];exact .opened h
  | cycle h e => simp [phi,total,←cost_ring];exact .closed h e
  | plus _ _ u v => rw [phi,total_append];exact u.plus v
theorem F.parts (p : F g i) : ∃ a, Parts g a ∧ phi a=i := by
  induction p with
  | nil => exact ⟨_,.nil,rfl⟩
  | opened h => exact ⟨_,.line h,by simp [phi,total,Edits.price,fee]⟩
  | @closed x y n g h e =>
    have v := h.parity
    rw [if_pos e] at v
    have eq : n=2*(n/2)+1 := by omega
    rw [eq] at h ⊢
    exact ⟨_,.cycle h e,by simp [phi,total,cost_ring]⟩
  | plus _ _ ih jh =>
    obtain ⟨_,u,e⟩ := ih
    obtain ⟨_,v,w⟩ := jh
    exact ⟨_,u.plus v,by rw [phi,total_append];unfold phi at e w;rw [e,w]⟩

theorem closed_shape (p : P x y n g) (c : x.c=y.c) (h : Circle l) (e : mass l=n+1) :
    ∃ a,Parts (E x y+g) a ∧ Shape l a := by
  have t := p.parity
  rw [if_pos c] at t
  have k : n=2*(n/2)+1 := by omega
  rw [k] at p
  exact ⟨_,.cycle p c,.cycle h (by omega)⟩

theorem Ready.shape {u v} (q : Ready l (free u) (free v) d)
    (p : Trail l (free u) (free v)) : ∃ a,Parts d.body a ∧ Shape l a := by
  obtain ⟨x,y,n,g,h,z,k,w,rfl⟩ := q
  have t := h.parity
  simp only [agrees] at z k
  subst u;subst v
  exact ⟨_,.line h,.line p w (by unfold ov; cases a : x.c <;> cases b : y.c <;> simp [a,b] at t ⊢ <;> omega)⟩

noncomputable def expandOpen (d : D) := d.body+d.ports true+d.ports false
theorem Source.before (q : Source l d) :
    Parts (expandOpen d) (l.map (fun k => Part.P k.len)) := by
  induction q with
  | nil => simp [expandOpen];exact .nil
  | @atom k a w =>
    obtain ⟨x,y,n,g,p,_,_,h,rfl⟩ := w
    simp [mass,total] at h
    have e : k.len=n := by omega
    have gt (x : S) (t : Tip) : expandOpen (tag x t)=U x := by
      cases t with
      | pin s c => cases s <;>simp [tag,post,expandOpen]
      | free => simp [tag,solid,expandOpen]
    have gz (a b) : expandOpen (a+b)=expandOpen a+expandOpen b := by
      simp only [expandOpen,dp,db];ac_rfl
    rw [gz,gz,gt,gt]
    simp [expandOpen,solid,e]
    exact .line p
  | @add l r a b _ _ ih jh =>
    rw [List.map_append,show expandOpen (a+b)=expandOpen a+expandOpen b by
      simp only [expandOpen,dp,db];ac_rfl]
    exact ih.plus jh

theorem Shape.realize (q : Shape l a) (s : Source l d) :
    ∃ t,Sew d t ∧ Empty t ∧ Parts t.body a := by
  induction q generalizing d with
  | nil =>
    rw [s.empty rfl]
    exact ⟨0,.stay _,by simp [Empty],.nil⟩
  | @line l u v n tr e _ =>
    obtain ⟨t,h,k⟩ := tr.realize s
    obtain ⟨x,y,m,g,p,_,_,r,rfl⟩ := k
    have eq : m=n := by omega
    subst m
    exact ⟨_,h,by simp [Empty,tag,solid],.line p⟩
  | @cycle l k tr e =>
    obtain ⟨side,c,p⟩ := tr
    obtain ⟨t,h,k'⟩ := p.realize s
    obtain ⟨x,y,m,g,u,o,w,v,rfl⟩ := k'
    have eq : m=2*k+1 := by omega
    subst m
    have col : x.c=y.c := Eq.trans o (Eq.symm w)
    exact ⟨_,h.seq ((Sew.stitch side col).beside (.stay (solid g _))),by simp [Empty,joint,solid],.cycle u col⟩
  | plus _ _ ih jh =>
    obtain ⟨_,_,rfl,u,v⟩ := s.split
    obtain ⟨_,g,z,f⟩ := ih u
    obtain ⟨_,h,w,k⟩ := jh v
    exact ⟨_,g.beside h,fun s x=>by simp [z s x,w s x],f.plus k⟩
  | perm pe _ ih => exact ih (s.perm pe.symm)
end Bicolor.Raw
