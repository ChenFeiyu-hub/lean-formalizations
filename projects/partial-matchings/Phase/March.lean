import Phase.Arrow

/-! Successive addresses have consecutive indices. Row order is a proof of acyclicity rather than extra matching data. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {f : Choice}

theorem off (n : (l++r).Nodup) (m : x∈r) : x∉l :=
  fun h => (unique n).2.2 x h m

theorem Arrow.indices (h : Arrow p f l a b) (n : l.Nodup) :
    l.idxOf a.1=0 ∧ l.idxOf b.1+1=l.length := by
  induction h with
  | atom x => simp [source,sink,List.idxOf_cons]
  | tie x y _ u v =>
    obtain ⟨i,j⟩ := u (unique n).1
    obtain ⟨k,m⟩ := v (unique n).2.1
    rw [List.idxOf_append,if_pos x.strand.ends.1,List.idxOf_append,if_neg (off n y.strand.ends.2),List.length_append]
    omega

theorem Arrow.next (h : Arrow p f l a b) (n : l.Nodup) (m : x∈l) (z : x≠b.1) :
    ∃ y,y∈l ∧ edge p (sink f x) (source f y) ∧ l.idxOf y=l.idxOf x+1 := by
  induction h with
  | atom => exact False.elim (z (List.mem_singleton.mp m))
  | @tie l r a b c d s t e u v =>
    obtain ⟨o,i,_⟩ := unique n
    rcases List.mem_append.mp m with m|m
    · by_cases j : x=b.1
      · subst x
        have k : edge p (sink f b.1) (source f c.1) := by
          simpa only [edge,sink,source,s.labels.2,t.labels.1] using e
        refine ⟨c.1,List.mem_append_right _ t.strand.ends.1,k,?_⟩
        rw [List.idxOf_append,if_neg (off n t.strand.ends.1),List.idxOf_append,if_pos m,
          (s.indices o).2,(t.indices i).1,Nat.zero_add]
      obtain ⟨y,g,h,l₁⟩ := u o m j
      exact ⟨_,List.mem_append_left _ g,h,by rw [List.idxOf_append,if_pos g,List.idxOf_append,if_pos m,l₁]⟩
    · obtain ⟨y,g,h,l₁⟩ := v i m z
      exact ⟨_,List.mem_append_right _ g,h,by
        rw [List.idxOf_append,if_neg (off n g),List.idxOf_append,if_neg (off n m),l₁];omega⟩

theorem Arrow.previous (h : Arrow p f l a b) (n : l.Nodup) (m : x∈l) (z : x≠a.1) :
    ∃ y,y∈l ∧ edge p (sink f y) (source f x) := by
  induction h with
  | atom => exact False.elim (z (List.mem_singleton.mp m))
  | @tie l r a b c d s t e u v =>
    rcases List.mem_append.mp m with m|m
    · obtain ⟨y,g,k⟩ := u (unique n).1 m z
      exact ⟨y,List.mem_append_left _ g,k⟩
    · by_cases j : x=c.1
      · subst x
        exact ⟨b.1,List.mem_append_left _ s.strand.ends.2,by
          simpa only [edge,sink,source,s.labels.2,t.labels.1] using e⟩
      obtain ⟨y,g,k⟩ := v (unique n).2.1 m j
      exact ⟨y,List.mem_append_right _ g,k⟩

def closedEnds (t : Nat → Tile) (p : Contact) (a b : End) :=
  edge p b a ∨ ∃ i j,face t a=free i ∧ face t b=free j
def aligned (p : Contact) (l : List Nat) (f : Choice) :=
  ∀x∈l,∀ i y j,p x i y j → (i=f x ∧ j=(!f y)) ∨ (j=f y ∧ i=(!f x))

theorem Arrow.align (h : Arrow p f l a b) (w : Fit t s p) (n : l.Nodup) (k : closedEnds t p a b) :
    aligned p l f := by
  intro x m i y j e
  by_cases z : i=f x
  · subst i;refine .inl ⟨rfl,?_⟩
    have E : edge p (sink f x) (y,j) := e
    by_cases u : x=b.1
    · subst x
      have D : sink f b.1=b := Prod.ext rfl h.labels.2.symm
      rw [D] at E
      rcases k with k|⟨_,_,_,v⟩
      · have := w.one E k
        exact show (y,j).2=(!f (y,j).1) by rw [this,h.labels.1]
      · exact False.elim (w.not_free E v)
    obtain ⟨v,_,e,_⟩ := h.next n m u
    have := w.one E e
    exact show (y,j).2=(!f (y,j).1) by rw [this];rfl
  · have d : i=(!f x) := by cases i <;> cases r : f x <;> simp_all
    subst i;refine .inr ⟨?_,rfl⟩
    have E : edge p (source f x) (y,j) := e
    by_cases u : x=a.1
    · subst x
      have D : source f a.1=a := Prod.ext rfl h.labels.1.symm
      rw [D] at E
      rcases k with k|⟨_,_,v,_⟩
      · have := w.one E (w.flip k)
        exact show (y,j).2=f (y,j).1 by rw [this,h.labels.2]
      · exact False.elim (w.not_free E v)
    obtain ⟨v,_,e⟩ := h.previous n m u
    have := w.one E (w.flip e)
    exact show (y,j).2=f (y,j).1 by rw [this];rfl

end Bicolor.Phase.Labels
