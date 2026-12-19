import Phase.Routes

/-! The same optimal routing realizes the circuit bound. We use the
closed-component invariant of Routing and the splice lift of Raw.Expand. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (ov tiny fours)

set_option maxHeartbeats 3600000

def stamp : Tile → Mark
  | plain (.bar ..) | skew .. => ⟨.both,false⟩
  | plain (.loop _ c _) | across c _ => ⟨paint c,false⟩
  | plain (.tail _ c _) => ⟨paint c,true⟩

theorem marked (k : Tile) : (stamp k).foot =
    summary (isBridge k) (colorLoop true k) (colorLoop false k) (endsHere true k) (endsHere false k) := by
  cases k with
  | plain k =>
    cases k with
    | bar => rfl
    | loop _ c | tail _ c => cases c <;> rfl
  | skew => rfl
  | across c => cases c <;> rfl

theorem needed (l : List Tile) : Needs (l.map stamp) = closedCount l := by
  have w : footprints (l.map stamp)=
      summary (bridges l) (loops l true) (loops l false) (tips l true) (tips l false) := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.map_cons,footprints,marked,ih]
      have a := counts l true
      have b := counts l false
      have c := entry k true
      have d := entry k false
      apply foot_ext <;> simp [Foot.plus,summary,bridges,loops,tips,total] at * <;> omega
  have a := counts l true
  have b := counts l false
  rw [Needs,w]
  exact need_summary _ _ _ _ _ (by omega) (by omega) (by omega)

def freeTip : Tip → Bool | free _ => true | _ => false
structure Carries (l : List Tile) (a b : Tip) (m : Mark) : Prop where
  live : Seen l m.hue
  left : ∀ s c,a=pin s c → m.hue.has c=true
  right : ∀ s c,b=pin s c → m.hue.has c=true
  terminal : m.free=(freeTip a || freeTip b)
  same : ∀ tail,Needs (l.map stamp++tail)=Needs (m::tail)

theorem perm_needs {x y} (p : List.Perm x y) : Needs x=Needs y := congrArg Foot.need (feet_perm p)

private theorem rotate (l r t : List Mark) : Needs (l++(r++t))=Needs (r++(l++t)) := by
  rw [←List.append_assoc,←List.append_assoc]
  exact perm_needs (List.perm_append_comm.append_right _)

theorem atom_carries (k : Tile) : Carries [k] k.L k.R (stamp k) := by
  constructor
  · intro c v
    refine ⟨k,.head _,?_⟩
    cases k with
    | plain k =>
      cases k with
      | bar s => exact ⟨s,by cases c <;> simp [L,R,Raw.K.L,Raw.K.R]⟩
      | loop s i | tail s i =>
        exact ⟨s,.inl (by cases i <;> cases c <;>
          simp [L,Raw.K.L,stamp,Hue.has,Hue.r,Hue.b,paint] at v ⊢)⟩
    | across i =>
      exact ⟨true,.inl (by cases i <;> cases c <;> simp [L,stamp,Hue.has,Hue.r,Hue.b,paint] at v ⊢)⟩
    | skew s =>
      cases c
      · exact ⟨!s,.inr rfl⟩
      · exact ⟨s,.inl rfl⟩
  · intro s c w
    cases k with
    | plain k =>
      cases k <;> cases c <;> simp [L,Raw.K.L] at w <;> rcases w with ⟨rfl,rfl⟩ <;> rfl
    | skew | across => cases c <;> simp [L] at w <;> rcases w with ⟨_,rfl⟩ <;> rfl
  · intro s c w
    cases k with
    | plain k =>
      cases k <;> cases c <;> simp [R,Raw.K.R] at w <;> rcases w with ⟨rfl,rfl⟩ <;> rfl
    | skew | across => cases c <;> simp [R] at w <;> rcases w with ⟨_,rfl⟩ <;> rfl
  · cases k with
    | plain k => cases k <;> rfl
    | skew | across => rfl
  · intro; rfl

variable {l r : List Tile} {a b : Tip} {i j : Int}

theorem Trail.carries (t : Trail l a b) : ∃ m, Carries l a b m := by
  induction t with
  | leaf k => exact ⟨_,atom_carries k⟩
  | inv k =>
    have h := atom_carries k
    exact ⟨_,h.live,h.right,h.left,by rw [h.terminal,Bool.or_comm],h.same⟩
  | @perm l r a b p _ ih =>
    obtain ⟨m,u⟩ := ih
    refine ⟨m,?_,u.left,u.right,u.terminal,fun t =>
      (perm_needs ((p.map stamp).symm.append_right t)).trans (u.same t)⟩
    intro c h
    obtain ⟨k,v,e⟩ := u.live c h
    exact ⟨k,p.mem_iff.mp v,e⟩
  | @cat a b s c l r _ _ ih jh =>
    obtain ⟨x,u⟩ := ih
    obtain ⟨y,v⟩ := jh
    have meet : x.hue.meet y.hue=true := by
      have f := u.right _ _ rfl
      have g := v.left _ _ rfl
      cases c <;> simp [Hue.has] at f g <;> simp [Hue.meet,f,g]
    have inc (i : Bool) (w : x.hue.has i=true ∨ y.hue.has i=true) :
        (x.hue.merge y.hue).has i=true := by
      unfold Hue.merge
      split
      · rename_i e;rw [←e] at w;exact w.elim id id
      · cases i <;> rfl
    refine ⟨x.join y,u.live.sum v.live,fun _ i e => inc i (.inl (u.left _ _ e)),
      fun _ i e => inc i (.inr (v.right _ _ e)),?_,?_⟩
    · simp [Mark.join,u.terminal,v.terminal,freeTip]
    · intro tail
      rw [List.map_append,List.append_assoc,u.same]
      change Needs ([x]++(_++_))=_
      rw [rotate,v.same]
      exact (perm_needs (.swap x y _)).trans (needs_merge x y tail meet)

def EndPart (m : Mark) (l : List Tile) (i : Int) := Seen l m.hue ∧
  if m.free then ∃ a b, Trail l (free a) (free b) ∧ i=ov a b else Circle l ∧ i=0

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



theorem cover_add {a b} (p : Cover EndPart a l i) (q : Cover EndPart b r j) :
    Cover EndPart (a++b) (l++r) (i+j) := by
  induction p with
  | nil => simpa using q
  | cons u _ e ih =>
    rw [List.cons_append,Int.add_assoc]
    exact .cons u ih (by rw [←List.append_assoc];exact e.append_right _)

theorem Rem.marks (h : Rem l i j) :
    ∃ ms,Cover EndPart ms l i ∧ cost ms=j ∧
      ∀ t,Needs (l.map stamp++t)=Needs (ms++t) := by
  induction h with
  | nil => exact ⟨[],.nil,rfl,fun _ => rfl⟩
  | @line l a b u =>
    obtain ⟨m,f⟩ := u.carries
    have g : m.free=true := f.terminal
    have v : EndPart m l (ov a b) := ⟨f.live,by rw [if_pos g];exact ⟨_,_,u,rfl⟩⟩
    exact ⟨[m],by simpa using Cover.cons v Cover.nil (List.Perm.refl _),by simp [cost,g],f.same⟩
  | @ring l u =>
    obtain ⟨s,c,t⟩ := u
    obtain ⟨m,f⟩ := t.carries
    have g : m.free=false := f.terminal
    have v : EndPart m l 0 := ⟨f.live,by simp [g];exact ⟨_,_,t⟩⟩
    exact ⟨[m],by simpa using Cover.cons v Cover.nil (List.Perm.refl _),by simp [cost,g],f.same⟩
  | perm p _ ih =>
    obtain ⟨ms,a,b,c⟩ := ih
    exact ⟨_,a.move p rfl,b,fun t =>
      (perm_needs ((p.map stamp).symm.append_right t)).trans (c t)⟩
  | @add l r i j u v _ _ ih jh =>
    obtain ⟨m,c,d,e⟩ := ih
    obtain ⟨n,a,b,f⟩ := jh
    have app (x y : List Mark) : cost (x++y)=cost x+cost y := by
      induction x <;>simp [cost,Int.add_assoc, *]
    refine ⟨_,cover_add c a,by rw [app,d,b],?_⟩
    intro t
    rw [List.map_append,List.append_assoc,e,rotate,f,List.append_assoc,rotate n m t]

theorem cover_rem {xs} (h : Cover EndPart xs l i) : Rem l i (cost xs) := by
  induction h with
  | nil => exact .nil
  | @cons x y a b l i j u _ p ih =>
    have v := u.2
    split at v
    · rename_i e
      obtain ⟨c,d,t,rfl⟩ := v
      rw [cost,if_pos e]
      exact .perm p.symm (.add (.line t) ih)
    · rename_i e
      obtain ⟨t,rfl⟩ := v
      rw [cost,if_neg e]
      exact .perm p.symm (.add (.ring t) ih)

theorem Rem.optimize_circles (h : Rem l i j) :
    closedCount l≤j ∧ Rem l i (closedCount l) := by
  obtain ⟨ms,t,k,f⟩ := h.marks
  have v := f []
  simp only [List.append_nil,needed] at v
  obtain ⟨z,ys,p,e⟩ := circle_minimum ms
  rw [v,←k]
  exact ⟨z,by rw [←e];exact cover_rem (exchange p t)⟩

theorem attain_both {l} (h : evenSides l) : Rem l (oddMin l) (closedCount l) := by
  obtain ⟨_,r⟩ := exists_odd h
  exact r.optimize_circles.2
end Bicolor.Phase
