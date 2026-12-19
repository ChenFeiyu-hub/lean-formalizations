import Phase.Direction

/-! An increasing order forces every cycle through its named exception. Two disjoint cycles cannot both pass the same name. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {f : Choice} {o : Option Nat}

theorem peak (l : List Nat) (m : Nat → Nat) (h : 0<l.length) :
    ∃ z∈l,∀x∈l,m x≤m z := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    by_cases e : l=[]
    · exact ⟨x,.head _,by simp [e]⟩
    obtain ⟨z,v,g⟩ := ih (by cases l <;> simp_all)
    by_cases u : m x≤m z
    · refine ⟨z,.tail _ v,?_⟩
      intro a j
      rcases List.mem_cons.mp j with rfl|j
      · exact u
      · exact g _ j
    · refine ⟨x,.head _,?_⟩
      intro a j
      rcases List.mem_cons.mp j with rfl|j
      · exact Nat.le_refl _
      · have := g _ j;omega

theorem Arrow.successor (h : Arrow p f l a b) (n : l.Nodup) (e : edge p b a) (m : x∈l) :
    ∃ y∈l,p x (f x) y (!f y) := by
  by_cases k : x=b.1
  · subst x;exact ⟨a.1,h.strand.ends.1,by simpa only [edge,h.labels.1,h.labels.2] using e⟩
  obtain ⟨y,v,g,_⟩ := h.next n m k
  exact ⟨y,v,g⟩

theorem Strand.exception (h : Strand p l a b) (w : Fit t s p) (n : l.Nodup)
    (e : edge p b a) (q : consistent p f) (d : stopsAt p f o) : ∃ x∈l,o=some x := by
  obtain ⟨m,k⟩ := d
  obtain ⟨x,j,z⟩ := peak l m h.nonempty
  have r : ∃ y∈l,p x (f x) y (!f y) := by
    rcases h.either w q with v|v
    · exact v.successor n e j
    · obtain ⟨y,u,g⟩ := v.successor ((List.reverse_perm _).symm.nodup n) (w.flip e) (List.mem_reverse.mpr j)
      exact ⟨y,List.mem_reverse.mp u,g⟩
  obtain ⟨y,u,g⟩ := r
  exact ⟨x,j,Classical.byContradiction fun v => Nat.not_lt_of_le (z _ u) (k x y g v)⟩

theorem Scheme.limit (h : Scheme t p l u) (w : Fit t s p) (n : l.Nodup)
    (q : consistent p f) (d : stopsAt p f o) :
    rings u=0 ∨ rings u=1 ∧ ∃ x∈l,o=some x := by
  induction h with
  | nil | line => exact .inl rfl
  | ring k e => exact .inr ⟨circle_one _,k.exception w n e q d⟩
  | perm e _ ih =>
    rcases ih (e.symm.nodup n) with x|⟨x,y,j,v⟩
    · exact .inl x
    · exact .inr ⟨x,y,e.mem_iff.mp j,v⟩
  | add _ _ ih jh =>
    rw [rings_add]
    rcases ih (unique n).1 with x|⟨x,a,h,i⟩ <;> rcases jh (unique n).2.1 with y|⟨y,b,k,j⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega,b,List.mem_append_right _ k,j⟩
    · exact .inr ⟨by omega,a,List.mem_append_left _ h,i⟩
    · exact False.elim ((unique n).2.2 _ h ((Option.some.inj (j.symm.trans i)) ▸ k))

theorem Scheme.mismatch (h : Scheme t p l u) (w : Fit t s p) (q : consistent p f) :
    u.u≤(mis t f l:Int) := by
  induction h with
  | nil => exact Int.le_refl 0
  | line k i j => exact k.lower w q i j
  | ring => rw [circle_odd];omega
  | add _ _ a b => rw [mis_sum,Score.add_u];omega
  | perm e _ ih => rw [←mis_perm e];exact ih

theorem guided (h : Scheme t p l u) (w : Fit t l p) (d : allow t l u o) :
    ∃ f,(mis t f l:Int)=u.u ∧ consistent p f ∧ stopsAt p f o := by
  obtain ⟨f,m,q,r,e⟩ := h.guide_all w w.nd d
  exact ⟨f,e,fun x i y j k => q x (w.ok (a:=(x,i)) (b:=(y,j)) k).1 i y j k,
    m,fun x y k => r x (w.ok (a:=(x,f x)) (b:=(y,!f y)) k).1 y k⟩

end Bicolor.Phase.Labels
