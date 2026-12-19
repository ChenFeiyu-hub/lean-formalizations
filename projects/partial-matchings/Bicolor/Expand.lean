import Bicolor.Project
namespace Bicolor.Raw
open Tip Routing
set_option maxHeartbeats 1800000

inductive Cover {α : Type} (P : α → List K → Int → Prop) : List α → List K → Int → Prop where
  | nil : Cover P [] [] 0
  | cons {a b l r t i j} : P a l i → Cover P b r j → t.Perm (l++r) → Cover P (a::b) t (i+j)

variable {α : Type} {Q : α → List K → Int → Prop} {xs ys : List α}
  {l r : List K} {i j : Int}
theorem Cover.move (h : Cover Q xs l i) (p : l.Perm r) (k : i=j) : Cover Q xs r j := by
  subst j
  cases h with
  | nil => have : r=[] := by simpa using p.symm
           rw [this]; exact .nil
  | cons a b e => exact .cons a b (p.symm.trans e)

theorem Cover.perm (h : Cover Q xs l i) (p : xs.Perm ys) : Cover Q ys l i := by
  induction p generalizing l i with
  | nil => exact h
  | cons _ _ ih => cases h with | cons a b e => exact .cons a (ih b) e
  | trans _ _ ih jh => exact jh (ih h)
  | swap =>
    cases h with
    | @cons a b l r t i j u v e =>
      cases v with
      | @cons x xs m n _ k h q z f =>
        rw [show i+(k+h)=k+(i+h) by omega]
        apply Cover.cons q (Cover.cons u z (.refl _))
        apply (e.trans (f.append_left l)).trans
        rw [←List.append_assoc,←List.append_assoc]
        exact List.perm_append_comm.append_right _

def Seen (l : List K) (h : Hue) := ∀ c,h.has c=true → Touch l c
theorem Seen.sum {u v : Hue} (p : Seen l u) (q : Seen r v) :
    Seen (l++r) (u.merge v) := by
  intro c e
  have z : u.has c=true ∨ v.has c=true := by
    cases u <;> cases v <;> cases c <;> simp_all [Hue.has,Hue.merge,Hue.r,Hue.b]
  rw [touch_append]
  exact z.imp (p _) (q _)

def RunPart (a : Arc) (l : List K) (i : Int) :=
  Trail l (first a) (last a) ∧ Seen l a.hue ∧ i=0

theorem singleRun (k : K) (d : Bool) : RunPart (orient (req k) d) [k] 0 := by
  refine ⟨?_,?_,rfl⟩
  · by_cases h : d=forward k
    · rw [h,(heads k).1,(heads k).2.1]; exact .leaf _
    have : d= !forward k := by cases d <;> cases z : forward k <;> simp_all
    rw [this,(heads k).2.2.1,(heads k).2.2.2]; exact .inv _
  · intro c e
    refine ⟨k,.head _,?_⟩
    cases k with
    | bar s n =>
      refine ⟨s,?_⟩
      cases c <;> simp [K.L,K.R]
    | loop s b n | tail s b n =>
      refine ⟨s,.inl ?_⟩
      cases d <;> cases c <;> cases b <;>
        simp [K.L,orient,req,tailArc,loopArc,paint,Hue.has,Hue.r,Hue.b] at *

theorem Assign.run {xs} (h : Assign (l.map req) xs) : Cover RunPart xs l 0 := by
  induction l generalizing xs with
  | nil =>
    obtain ⟨v,u,k⟩ := h
    have e := u.length_eq
    have a := k.length_eq
    simp at e a
    have : xs=[] := List.length_eq_zero_iff.mp (by omega)
    rw [this]
    exact .nil
  | cons x l ih =>
    obtain ⟨d,t,e,f⟩ := h.pop
    exact (Cover.cons (singleRun x d) (ih f) (List.Perm.refl (x::l))).perm e.symm

theorem contractions {xs ys} (h : Thread xs ys) (p : Cover RunPart xs l i) :
    Cover RunPart ys l i := by
  induction h generalizing l i with
  | stop => exact p
  | @join xs ys x y rest pt pe u v _ _ ih =>
    cases p.perm pe with
    | @cons _ _ a b _ d j q t e =>
      cases t with
      | @cons _ _ g r _ k m h w f =>
        rcases pt with ⟨c,s⟩
        have z : Trail (a++g) (first x) (last y) := by
          have tx := q.1
          have ty := h.1
          rw [show last x=pin (!s) c by simp [last,u]] at tx
          rw [show first y=pin s c by simp [first,v]] at ty
          exact .cat tx (by simpa using ty)
        apply ih
        rw [←Int.add_assoc]
        refine .cons (l:=a++g) ⟨z,q.2.1.sum h.2.1,by rw [q.2.2,h.2.2];rfl⟩ w ?_
        rw [List.append_assoc]
        exact e.trans (f.append_left _)

def EndPart (m : Mark) (l : List K) (i : Int) := Seen l m.hue ∧
  if m.free then ∃ a b, Trail l (free a) (free b) ∧ i=ov a b else Circle l ∧ i=0

theorem finish_part {a} (p : RunPart a l i) (e : a.src=a.dst) :
    EndPart a.mark l (odd a) := by
  refine ⟨p.2.1,?_⟩
  have t := p.1
  cases h : a.dst with
  | none =>
    simp [first,last,e,h] at t
    rw [if_pos (by simp [Arc.mark,e,h])]
    exact ⟨_,_,t,by simp [ov,odd,e,h]⟩
  | some w =>
    rcases w with ⟨c,s⟩
    simp [first,last,e,h] at t
    simp [Arc.mark,odd,e,h]
    exact ⟨s,c,t⟩

theorem cap {xs} (d : Done xs) (p : Cover RunPart xs l i) :
    Cover EndPart (xs.map Arc.mark) l (total odd xs) := by
  induction p with
  | nil => exact .nil
  | cons q _ e ih =>
    exact .cons (finish_part q (d _ (.head _))) (ih (fun _ h => d _ (.tail _ h))) e

theorem end_insert {x y : Mark} (u : EndPart x l i) (v : EndPart y r j)
    (c : x.free=false) (k : x.hue.meet y.hue=true) :
    EndPart (x.join y) (l++r) (i+j) := by
  obtain ⟨a,t⟩ := u
  obtain ⟨b,w⟩ := v
  simp [c] at t
  obtain ⟨p,rfl⟩ := t
  have h : ∃ s,Touch l s ∧ Touch r s := by
    simp [Hue.meet] at k
    rcases k with q|q
    · exact ⟨true,a _ q.1,b _ q.2⟩
    · exact ⟨false,a _ q.1,b _ q.2⟩
  obtain ⟨s,h1,h2⟩ := h
  refine ⟨a.sum b,?_⟩
  simp only [Mark.join,c,Bool.false_or,Int.zero_add]
  split at w
  · rename_i e
    obtain ⟨x,y,t,z⟩ := w
    rw [if_pos e]
    exact ⟨_,_,t.insert p h1 h2,z⟩
  · rename_i e
    obtain ⟨⟨x,y,t⟩,z⟩ := w
    rw [if_neg e]
    exact ⟨⟨_,_,t.insert p h1 h2⟩,z⟩

theorem exchange {xs ys} (h : Splice xs ys) (p : Cover EndPart xs l i) :
    Cover EndPart ys l i := by
  induction h generalizing l i with
  | stop => exact p
  | merge pe u v _ ih =>
    cases p.perm pe with
    | cons a b e =>
      cases b with
      | cons h w f =>
        apply ih
        rw [←Int.add_assoc]
        refine .cons (end_insert a h u v) w ?_
        rw [List.append_assoc];exact e.trans (f.append_left _)

theorem unpack {xs} (p : Cover EndPart xs l i) : ∃ a, Packing l a ∧ a ≤ i+2*cost xs := by
  induction p with
  | nil => exact ⟨_,.nil,by decide⟩
  | @cons a b l r t i j q _ e ih =>
    obtain ⟨d,f,v⟩ := ih
    have w := q.2
    split at w
    · rename_i h
      obtain ⟨x,y,k,u⟩ := w
      exact ⟨_,.perm e.symm (.add (.path k) f),by simp [cost,h];omega⟩
    · rename_i h
      obtain ⟨k,z⟩ := w
      refine ⟨_,.perm e.symm (.add (.ring k) f),?_⟩
      simp [cost,h]
      unfold value
      repeat' split
      all_goals omega

theorem expand {x l r cs} (h : From x l) (p : l.Perm (cs.flatMap used++r))
    (w : Wiring x (tally cs)) :
    ∃ i, Packing r i ∧ i ≤ w.u+2*w.L := by
  have a : Assign (r.map req) ((tally cs).pool x w.d w.e) :=
    ((Assign.ofSite _ _ _).append (Assign.ofSite _ _ _)).perm (residual h p).symm (.refl _)
  exact unpack (exchange w.spliced (cap w.joined.done (contractions w.joined a.run)))
end Bicolor.Raw
