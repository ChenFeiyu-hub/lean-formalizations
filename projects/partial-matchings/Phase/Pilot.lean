import Phase.March

/-! Each line has an increasing rank. On a cycle the order starts just after the given named fragment. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {f : Choice} {o : Option Nat}

def rises (p : Contact) (l : List Nat) (f : Choice) (o : Option Nat) (m : Nat → Nat) :=
  ∀x∈l,∀ y,p x (f x) y (!f y) → o≠some x → m x<m y
def guide (t : Nat → Tile) (p : Contact) (l : List Nat) (i : Int) (o : Option Nat) :=
  ∃ f m,aligned p l f ∧ rises p l f o m ∧ (mis t f l:Int)=i

def rankAt (l : List Nat) (z x : Nat) :=
  if l.idxOf x≤l.idxOf z then l.idxOf x+l.length else l.idxOf x

theorem pos_inj (m : x∈l) (v : y∈l) (e : l.idxOf x=l.idxOf y) : x=y := by
  induction l with
  | nil => cases m
  | cons z l ih =>
    by_cases a : z=x <;> by_cases b : z=y
    · exact a.symm.trans b
    · subst x;simp [List.idxOf_cons,show (z==y)=false by simpa using b] at e
    · subst y;simp [List.idxOf_cons,show (z==x)=false by simpa using a] at e
    · refine ih ((List.mem_cons.mp m).resolve_left (Ne.symm a)) ((List.mem_cons.mp v).resolve_left (Ne.symm b)) ?_
      simpa [List.idxOf_cons,show (z==y)=false by simpa using b,show (z==x)=false by simpa using a] using e

theorem rank_step (q : z∈l) (m : x∈l) (n : x≠z)
    (e : l.idxOf y=l.idxOf x+1 ∨ l.idxOf y=0 ∧ l.idxOf x+1=l.length) :
    rankAt l z x<rankAt l z y := by
  have u := List.idxOf_lt_length q
  have t : l.idxOf x≠l.idxOf z := fun k => n (pos_inj m q k)
  unfold rankAt
  repeat' split
  all_goals omega

theorem Arrow.progress (h : Arrow p f l a b) (w : Fit t s p) (n : l.Nodup)
    (m : x∈l) (e : p x (f x) y (!f y)) :
    l.idxOf y=l.idxOf x+1 ∨ x=b.1 ∧ edge p b (source f y) := by
  have E : edge p (sink f x) (source f y) := e
  by_cases u : x=b.1
  · refine .inr ⟨u,?_⟩
    subst x;rw [show sink f b.1=b from Prod.ext rfl h.labels.2.symm] at E;exact E
  obtain ⟨v,_,g,k⟩ := h.next n m u
  have d : y=v := congrArg Prod.fst (w.one E g)
  exact .inl (d ▸ k)

theorem Arrow.opened (h : Arrow p f l a b) (w : Fit t s p) (n : l.Nodup)
    (v : face t a=free i) (z : face t b=free j) (r : i=true ∨ j=false) (o : Option Nat) :
    guide t p l (Raw.ov i j) o := by
  refine ⟨f,fun x => l.idxOf x,h.align w n (.inr ⟨_,_,v,z⟩),?_,?_⟩
  · intro x m y e _
    rcases h.progress w n m e with k|⟨_,k⟩
    · change l.idxOf x<l.idxOf y;omega
    · exact False.elim (w.not_free k z)
  · rw [h.error w,v,z];cases i <;> cases j <;> simp_all [startFee,endFee,Raw.ov]

theorem Strand.open_guide (h : Strand p l a b) (w : Fit t s p) (n : l.Nodup)
    (v : face t a=free i) (z : face t b=free j) (o : Option Nat) :
    guide t p l (Raw.ov i j) o := by
  by_cases e : i=true ∨ j=false
  · obtain ⟨_,k⟩ := h.direct n
    exact k.opened w n v z e o
  · have u : i=false ∧ j=true := by cases i <;> cases j <;> simp_all
    obtain ⟨f,k⟩ := (h.reverse w).direct ((List.reverse_perm _).symm.nodup n)
    obtain ⟨g,m,c,r,d⟩ := k.opened w ((List.reverse_perm _).symm.nodup n) z v (.inl u.2) o
    rw [mis_perm (List.reverse_perm _),u.1,u.2] at d
    exact ⟨g,m,fun x t => c x (List.mem_reverse.mpr t),fun x t => r x (List.mem_reverse.mpr t),
      by rw [u.1,u.2,d];rfl⟩

theorem Strand.closed_guide (h : Strand p l a b) (w : Fit t s p) (n : l.Nodup)
    (v : edge p b a) (u : z∈l) : guide t p l 0 (some z) := by
  obtain ⟨f,k⟩ := h.direct n
  refine ⟨f,rankAt l z,k.align w n (.inl v),?_,?_⟩
  · intro x m y e d
    apply rank_step u m (fun a => d (by rw [a]))
    rcases k.progress w n m e with g|⟨g,j⟩
    · exact .inl g
    have y₁ : y=a.1 := congrArg Prod.fst (w.one j v)
    rw [y₁,g];exact .inr (k.indices n)
  · obtain ⟨_,_,_,_,f,g⟩ := w.ok v
    rw [k.error w,f,g];rfl

end Bicolor.Phase.Labels
