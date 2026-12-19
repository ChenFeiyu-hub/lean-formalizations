import Phase.Residual

/-! The five two-piece short circuits, with the two choices of end matching only for unit loops. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

def first : Coupon → Tile
  | redUnit => plain (.loop true true 0)
  | blueUnit => plain (.loop true false 0)
  | fTwo => plain (.bar true 1)
  | _ => plain (.bar true 0)
def second : Coupon → Tile
  | redUnit => plain (.loop false true 0)
  | blueUnit => plain (.loop false false 0)
  | gTwo => plain (.bar false 1)
  | _ => plain (.bar false 0)
def flex (h : Coupon) := h=redUnit ∨ h=blueUnit
def allowed (h : Coupon) (i : Bool) := i=false ∨ flex h
def stamp (t : Nat → Tile) (h : Coupon) (x y : Nat) (i : Bool) :=
  t x=first h ∧ t y=second h ∧ allowed h i
def tied (p : Contact) (x y : Nat) (i : Bool) := ∀ b,p x b y (b != i)
def smallPair (x y : Nat) (i : Bool) : Contact := fun u a v b =>
  (u=x ∧ v=y ∧ b=(a != i)) ∨ (u=y ∧ v=x ∧ a=(b != i))

theorem both_kinds (n : h≠four) : used h=[first h,second h] := by
  cases h <;> (try rfl) <;> contradiction

theorem no_cross (h k : Coupon) : first h≠second k := by cases h <;> cases k <;> decide

theorem same_stamp (n : h≠four) (m : k₀≠four)
    (x : first h=first k₀) (y : second h=second k₀) : h=k₀ := by
  cases h <;> cases k₀ <;> simp [first,second] at * <;> contradiction

theorem stamp.diff (d : stamp t h x y i) : x≠y :=
  fun e => no_cross h h (d.1.symm.trans ((congrArg t e).trans d.2.1))

theorem shape_pins (a : allowed h i) (b : Bool) :
    ∃ c,endAt (first h) b=pin true c ∧ endAt (second h) (b != i)=pin false c := by
  cases h <;> cases i <;> cases b <;>
    simp [first,second,endAt,Tile.L,Tile.R,Raw.K.L,Raw.K.R,allowed,flex] at *

theorem shape_ports (h : Coupon) (b : Bool) :
    (∃ c,endAt (first h) b=pin true c) ∧ (∃ c,endAt (second h) b=pin false c) := by
  have t := shape_pins (h:=h) (i:=false) (.inl rfl) b
  obtain ⟨c,v,w⟩ := t
  exact ⟨⟨_,v⟩,c,by simpa using w⟩

theorem stamp.pins (d : stamp t h x y i) (b : Bool) :
    ∃ c,face t (x,b)=pin true c ∧ face t (y,(b != i))=pin false c := by
  simp only [face,d.1,d.2.1];exact shape_pins d.2.2 b

@[simp] theorem twice (i j : Bool) : ((j != i) != i)=j := by cases i <;> cases j <;> rfl
@[simp] theorem reverse_twice (i j : Bool) : (!(j != i))=((!j) != i) := by cases i <;> cases j <;> rfl

theorem pair_tied (x y i) : tied (smallPair x y i) x y i := fun _ => .inl ⟨rfl,rfl,rfl⟩

theorem pair_at (e : smallPair x y i z j a.1 a.2) :
    (z=x ∧ a=(y,j != i)) ∨ (z=y ∧ a=(x,j != i)) := by
  rcases e with ⟨e,m,v⟩|⟨e,m,v⟩
  · exact .inl ⟨e,Prod.ext m v⟩
  · exact .inr ⟨e,Prod.ext m (by simp [v])⟩

theorem stamp.fit (d : stamp t h x y i) : Fit t [x,y] (smallPair x y i) := by
  have z := d.diff
  refine ⟨by simp [z],?_,?_,?_,?_⟩
  · intro a b e;exact Or.symm e |>.imp (fun h => ⟨h.2.1,h.1,h.2.2⟩) (fun h => ⟨h.2.1,h.1,h.2.2⟩)
  · rintro ⟨m,b⟩ c e
    rcases pair_at (a:=c) e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨c,u,v⟩ := d.pins b
      exact ⟨.head _,.tail _ (.head _),_,_,u,v⟩
    · obtain ⟨c,u,v⟩ := d.pins (b != i)
      rw [twice] at v
      exact ⟨.tail _ (.head _),.head _,_,_,v,u⟩
  · rintro ⟨m,b⟩ s k v _
    simp at v
    rcases v with rfl|rfl
    · exact ⟨(y,b != i),.inl ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨(x,b != i),.inr ⟨rfl,rfl,(twice _ _).symm⟩⟩
  · intro a b c e f
    rcases pair_at (a:=b) e with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
      rcases pair_at (a:=c) f with ⟨v,rfl⟩|⟨v,rfl⟩
    · rfl
    · exact False.elim (z (u.symm.trans v))
    · exact False.elim (z (v.symm.trans u))
    · rfl

theorem stamp.scheme (d : stamp t h x y i) (n : h≠four) :
    Scheme t (smallPair x y i) [x,y] (shortList [h]) := by
  have k := (Strand.atom (p:=smallPair x y i) x true).tie
    (.atom y (false != i)) (pair_tied x y i false)
  have g : edge (smallPair x y i) (y,!(false != i)) (x,true) :=
    d.fit.flip (a:=(x,true)) (b:=(y,!(false != i))) (by
      change smallPair _ _ _ _ _ _ _
      simpa using (pair_tied x y i true))
  have a := Scheme.ring (t:=t) k g
  rw [←short_charge,both_kinds n]
  simpa only [List.map_cons,List.map_nil,d.1,d.2.1,List.cons_append,List.nil_append] using a

end Bicolor.Phase.Labels
