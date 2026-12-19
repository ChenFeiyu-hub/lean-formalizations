import Phase.Pilot

/-! Gluing ranks on disjoint components. A nonempty matching without terminals cannot be made entirely of lines. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {f : Choice} {o : Option Nat}

def no_free (t : Nat → Tile) (l : List Nat) := ∀ a : End,a.1∈l → ∀ i,face t a≠free i

theorem no_free.subset (e : no_free t l) (w : r⊆l) : no_free t r := fun _ m => e _ (w m)
theorem Scheme.none_left (v : Scheme t p l u) (e : no_free t l) (m : rings u=0) : l=[] := by
  induction v with
  | nil => rfl
  | line k i => exact False.elim (e _ k.ends.1 _ i)
  | ring => rw [circle_one] at m;contradiction
  | add a b x y =>
    have := a.bounds.2.2.2.2.1
    have := b.bounds.2.2.2.2.1
    rw [rings_add] at m
    rw [x (e.subset (List.subset_append_left _ _)) (by omega),
      y (e.subset (List.subset_append_right _ _)) (by omega)];rfl
  | perm s _ ih => simpa [ih (e.subset (fun _ v => s.mem_iff.mp v)) m] using s.symm

theorem mis_glue (f g : Choice) (m : (l++r).Nodup) :
    mis t (glue l f g) (l++r)=mis t f l+mis t g r := by
  rw [mis_sum]
  unfold mis
  rw [List.map_congr_left (l:=l) (g:=fun x => errorsAt (t x) (f x))
    (fun x i => by rw [glue_left _ _ _ i]),
    List.map_congr_left (l:=r) (g:=fun x => errorsAt (t x) (g x))
    (fun x i => by rw [glue_right _ _ m _ i])]

theorem guide.glue_two {i j : Int} (a : guide t p l i o) (b : guide t p r j o)
    (n : (l++r).Nodup) (k : inside p l) (z : inside p r) : guide t p (l++r) (i+j) o := by
  obtain ⟨f,h,m,c,rfl⟩ := a
  obtain ⟨g,v,q,d,rfl⟩ := b
  refine ⟨glue l f g,glue l h v,?_,?_,by rw [mis_glue f g n,Int.natCast_add]⟩
  · intro x a i y j e
    rcases List.mem_append.mp a with a|a
    · have u : y∈l := k (x,i) (y,j) a e
      rw [glue_left _ _ _ a,glue_left _ _ _ u]
      exact m x a i y j e
    · have u : y∈r := z (x,i) (y,j) a e
      rw [glue_right _ _ n _ a,glue_right _ _ n _ u]
      exact q x a i y j e
  · intro x a y e b
    rcases List.mem_append.mp a with a|a
    · have u : y∈l := k (x,glue l f g x) (y,!glue l f g y) a e
      rw [glue_left _ _ _ a,glue_left _ _ _ u] at e ⊢
      exact c x a y e b
    · have u : y∈r := z (x,glue l f g x) (y,!glue l f g y) a e
      rw [glue_right _ _ n _ a,glue_right _ _ n _ u] at e ⊢
      exact d x a y e b

def allow (t : Nat → Tile) (l : List Nat) (u : Score) (o : Option Nat) :=
  rings u=0 ∨ rings u=1 ∧ no_free t l ∧ ∃ z,o=some z ∧ z∈l

theorem allow.smaller (h : allow t (l++r) (u+v) o) (a : Scheme t p l u) (b : Scheme t p r v) :
    allow t l u o := by
  have := a.bounds.2.2.2.2.1
  have := b.bounds.2.2.2.2.1
  unfold allow at h
  rw [rings_add] at h
  by_cases e : rings u=0
  · exact .inl e
  obtain ⟨_,k,z,rfl,w⟩ := h.resolve_left (by omega)
  have y := b.none_left (k.subset (List.subset_append_right _ _)) (by omega)
  exact .inr ⟨by omega,k.subset (List.subset_append_left _ _),z,rfl,by simpa [y] using w⟩

theorem Scheme.guide_all (h : Scheme t p l u) (w : Fit t s p) (n : l.Nodup)
    (d : allow t l u o) : guide t p l u.u o := by
  induction h with
  | nil => exact ⟨fun _ => true,fun _ => 0,by simp [aligned],by simp [rises],rfl⟩
  | line k i j => exact k.open_guide w n i j o
  | ring k e =>
    obtain ⟨_,_,x,rfl,h⟩ := d.resolve_left (by simp)
    rw [circle_odd];exact k.closed_guide w n e h
  | @add l r a b h g x y =>
    have b' : allow t (r++l) (b+a) o := by
      have z : b+a=a+b := by apply Score.ext <;> simp <;> omega
      rw [z]
      simpa [allow,no_free,List.mem_append,or_comm] using d
    exact (x (unique n).1 (d.smaller h g)).glue_two (y (unique n).2.1 (b'.smaller g h))
      n (h.within w (unique n).1) (g.within w (unique n).2.1)
  | perm e _ ih =>
    obtain ⟨f,m,a,b,v⟩ := ih (e.symm.nodup n) (by simpa only [allow,no_free,e.mem_iff] using d)
    exact ⟨f,m,fun x q => a x (e.mem_iff.mpr q),fun x q => b x (e.mem_iff.mpr q),
      by rw [←mis_perm e];exact v⟩

end Bicolor.Phase.Labels
