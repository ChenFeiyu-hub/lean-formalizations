import Phase.Census

/-! Transfer the minimum for terminal signs in Many.two_color to actual trails.
Cover is the multiset bookkeeping of Raw.Expand with Tile replacing K. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (ov tiny fours)

open Many (Link End Mix Routed)
inductive Cover {α : Type} (P : α → List Tile → Int → Prop) : List α → List Tile → Int → Prop where
  | nil : Cover P [] [] 0
  | cons {a b l r t i j} : P a l i → Cover P b r j → t.Perm (l++r) → Cover P (a::b) t (i+j)

variable {α : Type} {Q : α → List Tile → Int → Prop} {xs ys : List α}
  {l r : List Tile} {i j : Int}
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

def Seen (l : List Tile) (h : Hue) := ∀ c,h.has c=true → Touch l c
theorem Seen.sum {u v : Hue} (p : Seen l u) (q : Seen r v) :
    Seen (l++r) (u.merge v) := by
  intro c e
  have z : u.has c=true ∨ v.has c=true := by
    cases u <;> cases v <;> cases c <;> simp_all [Hue.has,Hue.merge,Hue.r,Hue.b]
  rw [touch_append]
  exact z.imp (p _) (q _)


def back : End Bool → Tip
  | .pin i s => pin s i
  | .tip c => free c
@[simp] theorem endpoint_back (x : Tip) : back (endpoint x)=x := by cases x <;> rfl

def OpenPart (v : Link Bool) (l : List Tile) (i : Int) :=
  Trail l (back v.1) (back v.2) ∧ i=0

theorem oriented {h} (w : Mix (l.map fragment) h) : Cover OpenPart h l 0 := by
  induction l generalizing h with
  | nil => cases w;exact .nil
  | cons k l ih =>
    cases w with
    | cons e m p =>
      rename_i v tail
      have a : OpenPart v [k] 0 := by
        refine And.intro ?_ rfl
        rcases e with rfl|rfl
        · simp [fragment];exact .leaf _
        · simp [fragment];exact .inv _
      exact (Cover.cons a (ih m) (List.Perm.refl (k::l))).perm p.symm

theorem route_tiles {h u} (q : Routed h u) (w : Cover OpenPart h l i) :
    ∃ j, Rem l u j := by
  induction q generalizing l i with
  | nil => cases w;exact ⟨_,.nil⟩
  | perm pe _ ih => exact ih (w.perm pe.symm)
  | @terminals c d g k _ ih =>
    cases w with
    | cons a b e =>
      obtain ⟨j,v⟩ := ih b
      rw [show k+(if c=d then 1 else 0)=ov c d+k by rw [Int.add_comm];rfl]
      exact ⟨_,.perm e.symm (.add (.line (a:=c) (b:=d) a.1) v)⟩
  | @close g k c s _ ih =>
    cases w with
    | cons a b e =>
      obtain ⟨j,v⟩ := ih b
      have t := a.1
      simp only [back] at t
      have ring : Circle _ := ⟨!s,c,by simpa using t⟩
      rw [←Int.zero_add k]
      exact ⟨_,.perm e.symm (.add (.ring ring) v)⟩
  | @join g k c s x y _ ih =>
    cases w with
    | @cons _ _ l r t _ _ a b e =>
      cases b with
      | @cons _ _ v _ _ _ _ m n f =>
        have z : OpenPart (x,y) (l++v) 0 := ⟨.cat (s:=s) (c:=c) a.1 m.1,rfl⟩
        apply ih (Cover.cons z n _)
        rw [List.append_assoc]
        exact e.trans (f.append_left _)

theorem exists_odd {l} (h : evenSides l) :
    ∃ j, Rem l (oddMin l) j := by
  obtain ⟨u,⟨g,w,q⟩,e⟩ := (odd_optimum h).2
  change u=oddMin l at e
  rw [←e]
  exact route_tiles q (oriented w)

def crosses (f : Many.Node Bool → Bool) (a b : Tip) :=
  Many.cross f (endpoint a,endpoint b)

theorem Trail.cut {s t} (h : Trail l s t) (f : Many.Node Bool → Bool) :
    Many.T (l.map fragment)=Many.nTip (endpoint s)+Many.nTip (endpoint t) ∧
    crosses f s t≤Many.cap (l.map fragment) f := by
  induction h with
  | leaf k | inv k =>
    simp [Many.T,Many.cap,Many.ends,crosses,fragment,total,Int.add_comm,Many.cross,eq_comm]
  | perm p _ ih =>
    unfold Many.T Many.cap
    rw [←total_perm _ (p.map _),←total_perm _ (p.map _)]
    exact ih
  | @cat a b s c l r _ _ ih jh =>
    have tri : crosses f a b≤crosses f a (pin s c)+crosses f (pin (!s) c) b := by
      unfold crosses Many.cross
      change (if f (Many.node (endpoint a))=f (Many.node (endpoint b)) then (0:Int) else 1) ≤
        (if f (Many.node (endpoint a))=f (.inl c) then 0 else 1)+
        (if f (.inl c)=f (Many.node (endpoint b)) then 0 else 1)
      cases f (Many.node (endpoint a)) <;> cases f (.inl c) <;>
        cases f (Many.node (endpoint b)) <;> decide
    simp only [List.map_append,Many.T,Many.cap,total_append,endpoint,Many.nTip] at ih jh ⊢
    omega

theorem Rem.cut (h : Rem l i j) {f} (q : Many.IsCut f) :
    Many.T (l.map fragment)≤2*i+2*Many.cap (l.map fragment) f := by
  induction h with
  | nil => simp [Many.T,Many.cap,total]
  | @line l c d tr =>
    have t := tr.cut f
    cases c <;> cases d <;>
      simp [crosses,endpoint,Many.nTip,Many.cross,Many.node,q.1,q.2,ov] at t ⊢ <;> omega
  | ring t =>
    obtain ⟨s,c,p⟩ := t
    have w := p.cut f
    simp [crosses,endpoint,Many.nTip,Many.cross,Many.node] at w;omega
  | perm p _ ih =>
    unfold Many.T Many.cap
    rw [←total_perm _ (p.map _),←total_perm _ (p.map _)]
    exact ih
  | add _ _ ih jh =>
    simp only [List.map_append,Many.T,Many.cap,total_append] at *
    omega

theorem Rem.lower_odd (p : Rem l i j) (h : evenSides l) : oddMin l≤i := by
  obtain ⟨u,f,m,c,_,e⟩ := Many.odd_cut (physical_net h).1
  obtain ⟨v,w,k⟩ := m.2
  have t := (odd_optimum h).1 _ w
  have r := p.cut c
  simp only [id] at k t
  omega
end Bicolor.Phase
