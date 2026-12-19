import Bicolor.Many
namespace Bicolor.Many
open Routing End
set_option maxHeartbeats 1000000
variable {α : Type} {g h t : Net α} {x y : End α} {k : Int}

theorem find_mate (i : α) (b : Bool) (g : Net α) (neg : total (count i b) g < 0) :
    ∃ y l, Mix g ((pin i (!b),y)::l) := by
  induction g with
  | nil => simp [total] at neg
  | cons a l ih =>
    obtain ⟨s,t⟩ := a
    by_cases u : s=pin i (!b)
    · subst s;exact ⟨_,_,.refl _⟩
    by_cases v : t=pin i (!b)
    · subst t;exact ⟨_,_,(Mix.refl l).turn _ _⟩
    have := side_nonneg i b s u
    have := side_nonneg i b t v
    simp only [total,count] at neg
    obtain ⟨_,_,p⟩ := ih (by omega)
    exact ⟨_,_,(p.keep _).right (.swap _ _ _)⟩

def HasOrientation (g : Net α) := ∃ h k, Mix g h ∧ Conserves h k

theorem HasOrientation.transfer (p : Mix g h) (q : HasOrientation h) : HasOrientation g := by
  obtain ⟨_,_,w,z⟩ := q
  exact ⟨_,_,p.trans w,z⟩

theorem Conserves.perm (p : Conserves g k) (e : g.Perm h) : Conserves h k :=
  fun f => (total_perm _ e).symm.trans (p f)

theorem oriented_pair (x : End α) (i : α) (b : Bool) (l : Net α)
    (p : Legal ((x,pin i b)::l))
    (rec : ∀ h : Net α, h.length≤l.length → Legal h → HasOrientation h) :
    HasOrientation ((x,pin i b)::l) := by
  by_cases v : x=pin i (!b)
  · subst x
    have p' : Legal ((pin i (!b),pin i (!(!b)))::l) := by simpa using p
    obtain ⟨r,k,u,w⟩ := rec l (Nat.le_refl _) p'.close
    exact ⟨_,_,u.keep _,by intro f;simpa [net,total,step,node] using w f⟩
  have e := p i b
  simp only [total,count,side_value] at e
  have := side_nonneg i b x v
  obtain ⟨y,r,z⟩ := find_mate i b l (by omega)
  have pr := (z.keep _).legal p
  obtain ⟨h,k,m,n⟩ := rec ((x,y)::r) (Nat.le_of_eq z.len.symm) pr.join
  apply HasOrientation.transfer (z.keep _)
  cases m with
  | @cons _ d _ t _ he u pe =>
    have a := n.perm pe
    rcases he with rfl|rfl
    · refine ⟨_,k,(u.keep (pin i (!b),y)).keep (x,pin i b),?_⟩
      intro f
      have := a f
      simp only [net,step,total,node] at this ⊢;omega
    · refine ⟨_,k,(u.turn (pin i (!b)) y).turn x (pin i b),?_⟩
      intro f
      have := a f
      simp only [net,step,total,node,Prod.swap] at this ⊢;omega

theorem orient_aux (n : Nat) (g : Net α) (size : g.length ≤ n) (p : Legal g) :
    HasOrientation g := by
  induction n generalizing g with
  | zero =>
    have h : g=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h]
    exact ⟨[],0,.nil,by simp [Conserves,net,total]⟩
  | succ n ih =>
    match g with
    | [] => exact ⟨[],0,.nil,by simp [Conserves,net,total]⟩
    | (x,pin i b)::l =>
      exact oriented_pair x i b l p (fun h u => ih h (by simp at size;omega))
    | (pin i b,tip a)::l =>
      have e := (Mix.refl l).turn (pin i b) (tip a)
      exact HasOrientation.transfer e (oriented_pair _ _ _ _ (e.legal p)
        (fun h u => ih h (by simp at size;omega)))
    | (tip a,tip b)::l =>
      obtain ⟨h,k,v,w⟩ := ih l (by simpa using size) p.tip
      refine ⟨_,k+(bit a-bit b),v.keep (tip a,tip b),?_⟩
      intro f
      rw [net,total,←net,w,step,node,node,Int.add_mul]
      cases a <;> cases b <;> simp [bit] <;> omega

theorem Legal.orient (p : Legal g) : HasOrientation g := orient_aux g.length g (Nat.le_refl _) p
end Bicolor.Many
