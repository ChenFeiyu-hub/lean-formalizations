import Phase.Stamp

/-! A short circuit can be marked by its first name alone. The opposite name and the exchange bit can then be read from its two physical contacts. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

def marked (t : Nat → Tile) (p : Contact) (h : Coupon) (x : Nat) :=
  h≠four ∧ ∃ y i,stamp t h x y i ∧ tied p x y i

noncomputable def marks (t : Nat → Tile) (p : Contact) (h : Coupon) (l : List Nat) : List Nat := by
  classical
  exact l.filter (fun x => decide (marked t p h x))
noncomputable def freq (t : Nat → Tile) (p : Contact) (h : Coupon) (l : List Nat) :=
  (marks t p h l).length

theorem mark_iff : x∈marks t p h l ↔ x∈l ∧ marked t p h x := by
  classical
  simp [marks]

theorem freq_count (w : l.Nodup) (t p h) :
    Count (fun x => x∈l ∧ marked t p h x) (freq t p h l) := by
  exact ⟨_,⟨w.sublist (show (marks t p h l).Sublist l from List.filter_sublist),
    fun _ => mark_iff⟩,rfl⟩

theorem freq_perm (v : l.Perm r) : freq t p h l=freq t p h r :=
  (v.filter _).length_eq

theorem freq_join : freq t p h (l++r)=freq t p h l+freq t p h r := by
  simp [freq,marks,List.filter_append]

theorem freq_cut : freq t (cut p l) h l=freq t p h l := by
  classical
  unfold freq marks
  apply congrArg List.length
  apply List.filter_congr
  intro x m
  simp [marked,tied,cut,m]

theorem freq_empty (z : ∀x∈l,¬marked t p h x) : freq t p h l=0 := by
  by_cases e : marks t p h l=[]
  · rw [freq,e];rfl
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ e
  exact False.elim (z _ (mark_iff.mp m).1 (mark_iff.mp m).2)

theorem tied.single (w : Fit t l p) (a : tied p x y i) (b : tied p x z j) :
    y=z ∧ i=j := by
  have e := w.one (a:=(x,false)) (b:=(y,false != i)) (c:=(z,false != j)) (a false) (b false)
  simpa using Prod.mk.inj e

theorem tied.reverse (w : Fit t l p) (a : tied p x y i) : tied p y x i := by
  intro j
  have v := w.flip (a:=(x,j != i)) (b:=(y,(j != i) != i)) (a (j != i))
  simpa [edge] using v

theorem tied.contains (w : Fit t l p) (a : tied p x y i) :
    inside p [x,y] ∧ cut p [x,y]=smallPair x y i := by
  have m := tied.reverse w a
  have g : cut p [x,y]=smallPair x y i := by
    funext u b v c
    apply propext
    constructor
    · rintro ⟨s,e⟩
      rcases List.mem_cons.mp s with rfl|d
      · have r := w.one (a:=(u,b)) (b:=(v,c)) (c:=(y,b != i)) e (a b)
        exact .inl ⟨rfl,Prod.mk.inj r⟩
      · have := List.mem_singleton.mp d;subst u
        have r := w.one (a:=(y,b)) (b:=(v,c)) (c:=(x,b != i)) e (m b)
        exact .inr ⟨rfl,(Prod.mk.inj r).1,by simp [(Prod.mk.inj r).2]⟩
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · exact ⟨.head _,a _⟩
      · exact ⟨.tail _ (.head _),by simpa using m (c != i)⟩
  refine ⟨?_,g⟩
  intro a b n e
  have v : edge (smallPair x y i) a b := g ▸ (show edge (cut p [x,y]) a b from ⟨n,e⟩)
  rcases v with ⟨_,v,_⟩|⟨_,v,_⟩
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr v))
  · exact List.mem_cons.mpr (.inl v)

theorem freq_pair (d : stamp t h x y i) (n : h≠four) (z : k₀≠four) :
    freq t (smallPair x y i) k₀ [x,y]=[h].count k₀ := by
  have u : ¬marked t (smallPair x y i) k₀ y := by
    rintro ⟨_,a,b,v,_⟩
    exact no_cross _ _ (v.1.symm.trans d.2.1)
  have v : marked t (smallPair x y i) k₀ x ↔ h=k₀ := by
    constructor
    · rintro ⟨_,a,b,q,w⟩
      obtain ⟨rfl,rfl⟩ := tied.single d.fit (pair_tied x y i) w
      exact same_stamp n z (d.1.symm.trans q.1) (d.2.1.symm.trans q.2.1)
    · rintro rfl
      exact ⟨n,_,_,d,pair_tied x y i⟩
  classical
  by_cases e : h=k₀ <;> simp [freq,marks,v,u,List.count_cons,e]

end Bicolor.Phase.Labels
