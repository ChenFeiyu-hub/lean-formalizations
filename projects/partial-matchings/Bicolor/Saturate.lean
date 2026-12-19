import Bicolor.Balance
namespace Bicolor.Many
open Routing End
set_option maxHeartbeats 1400000
variable {α : Type} {g h : Net α} {x y z : Node α} {k : Int}

/-- A directed trail consumes its edge occurrences. -/
inductive Trail : Net α → Node α → Node α → Prop where
  | nil (g u) : Trail g u u
  | push {g l : Net α} {s t : End α} {v} :
      g.Perm ((s,t)::l) → Trail l (node t) v → Trail g (node s) v

theorem Trail.append (p : Trail g x y) (a b : End α) (u : (a,b) ∈ g)
    (v : y=node a) : Trail g x (node b) := by
  induction p with
  | nil =>
    classical
    rw [v]
    exact .push (List.perm_cons_erase u) (.nil _ _)
  | push pe _ ih =>
    rcases List.mem_cons.mp (pe.mem_iff.mp u) with e|e
    · cases e
      exact .push pe (.nil _ _)
    · exact .push pe (ih e v)

theorem Trail.turn (p : Trail g x y) :
    ∃ h, Mix g h ∧ ∀ f : Node α → Bool,
      net h f=net g f+2*(bit (f y)-bit (f x)) := by
  induction p with
  | nil => exact ⟨_,.refl _,by simp⟩
  | @push g l a b v pe _ ih =>
    obtain ⟨h,u,w⟩ := ih
    refine ⟨_,(u.turn a b).left pe.symm,?_⟩
    intro f
    specialize w f
    rw [net,net,total_perm _ pe,total,total]
    simp only [step,net] at w ⊢;omega

theorem bound (g : Net α) (f : Node α → Bool) :
    net g f≤cap g f ∧ cap g f≤g.length := by
  unfold cap net
  induction g with
  | nil => simp [total]
  | cons e l ih =>
    cases p : f (node e.1) <;> cases q : f (node e.2) <;>
      simp [total,step,cross,p,q,bit] <;> omega

theorem Conserves.cut (u : Conserves g k) {f} (v : IsCut f) : net g f=k := by
  rw [u f,v.1,v.2];simp [bit]

theorem cap_net (f : Node α → Bool) (g : Net α)
    (z : ∀ e ∈ g, f (node e.2)=true → f (node e.1)=true) :
    cap g f=net g f := by
  unfold cap net
  induction g with
  | nil => rfl
  | cons e l ih =>
    specialize ih (fun y h => z y (.tail _ h))
    have h := z e (.head _)
    cases p : f (node e.1) <;> cases q : f (node e.2) <;>
      simp [total,step,cross,bit,p,q,ih] at h ⊢

theorem improve_or_cut (u : Conserves g k) :
    (∃ h, Mix g h ∧ Conserves h (k+2)) ∨ (∃ f, IsCut f ∧ cap g f=k) := by
  classical
  by_cases p : Trail g (.inr false) (.inr true)
  · obtain ⟨h,v,w⟩ := p.turn
    exact .inl ⟨_,v,fun f => by rw [w,u,Int.add_mul]⟩
  · let f : Node α → Bool := fun x => decide (¬ Trail g (.inr false) x)
    have c : IsCut f := ⟨by simp [f,p],by simp [f,Trail.nil]⟩
    refine .inr ⟨f,c,Eq.trans (cap_net f g ?_) (u.cut c)⟩
    rintro ⟨a,b⟩ v
    simp only [f,decide_eq_true_eq]
    exact fun n t => n (t.append a b v rfl)

theorem saturate_aux (n : Nat) (u : Conserves g k) (b : (g.length:Int)-k ≤ n) :
    ∃ h j f, Mix g h ∧ Conserves h j ∧ IsCut f ∧ cap g f=j := by
  induction n generalizing g k with
  | zero =>
    have a := bound g high
    have := u.cut (f:=high) ⟨rfl,rfl⟩
    exact ⟨_,_,high,.refl _,u,⟨rfl,rfl⟩,by omega⟩
  | succ n ih =>
    rcases improve_or_cut u with ⟨h,m,v⟩|⟨f,c,w⟩
    · obtain ⟨t,j,f,p,q,c,u⟩ := ih v (by rw [←m.len];omega)
      exact ⟨_,_,_,m.trans p,q,c,by rw [m.capacity];exact u⟩
    · exact ⟨_,_,_,.refl _,u,c,w⟩

/-- Integral orientation / minimum cut duality on even internal degrees. -/
theorem Legal.saturate (p : Legal g) :
    ∃ h j f, Mix g h ∧ Conserves h j ∧ IsCut f ∧ cap g f=j := by
  obtain ⟨h,k,m,u⟩ := p.orient
  obtain ⟨t,j,f,r,v,c,w⟩ := saturate_aux ((h.length:Int)-k).toNat u (by omega)
  exact ⟨_,_,_,m.trans r,v,c,by rw [m.capacity];exact w⟩
end Bicolor.Many
