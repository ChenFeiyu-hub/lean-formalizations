import Phase.Mark

/-! Recognizing a labelled two-piece circuit from its endpoints, independently of the supplied traversal. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

theorem contacts_on_two (w : Fit t [x,y] p) (f : t x=first h) (_g : t y=second h) (b : Bool) :
    ∃ j,p x b y j := by
  obtain ⟨c,q⟩ := (shape_ports h b).1
  have m : face t (x,b)=pin true c := by simp only [face,f,q]
  obtain ⟨⟨z,j⟩,e⟩ := w.hit (a:=(x,b)) (.head _) m
  obtain ⟨_,k,_,_,a,v⟩ := w.ok e
  have h₁ := (Raw.Tip.pin.inj (m.symm.trans a)).1
  rcases List.mem_cons.mp k with k|k
  · change z=x at k;subst z
    obtain ⟨d,u⟩ := (shape_ports h j).1
    simp only [face,f,u] at v
    have := (Raw.Tip.pin.inj v).1
    simp [←h₁] at this
  · have d : z=y := List.mem_singleton.mp k
    subst z;exact ⟨_,e⟩

theorem read_stamp (w : Fit t [x,y] p) (f : t x=first h) (g : t y=second h) :
    ∃ i,stamp t h x y i ∧ tied p x y i := by
  obtain ⟨b,r⟩ := contacts_on_two w f g false
  obtain ⟨c,v⟩ := contacts_on_two w f g true
  have n : b≠c := by
    intro e;subst c
    have a := w.flip (a:=(x,false)) (b:=(y,b)) r
    have d := w.flip (a:=(x,true)) (b:=(y,b)) v
    exact Bool.false_ne_true (congrArg Prod.snd (w.one a d))
  have k : c=(!b) := by cases c <;> cases b <;> simp_all
  refine ⟨b,⟨f,g,?_⟩,?_⟩
  · by_cases a : b=false
    · exact .inl a
    have : b=true := by cases b <;> simp_all
    subst b
    obtain ⟨_,_,s,u,i,j⟩ := w.ok (a:=(x,false)) (b:=(y,true)) r
    cases h <;> simp [face,endAt,f,g,first,second,Tile.L,Tile.R,Raw.K.L,Raw.K.R,allowed,flex] at i j ⊢ <;> simp_all
  · intro i;cases i
    · simpa using r
    · simpa [k] using v

theorem locked_two (d : stamp t h x y i) : no_free t [x,y] := by
  rintro ⟨z,b⟩ k j
  simp at k
  obtain ⟨⟨_,f⟩,⟨_,g⟩⟩ := shape_ports h b
  rcases k with rfl|rfl
  · simp [face,d.1,f]
  · simp [face,d.2.1,g]

theorem all_together (e : tied p x y i) (w : Fit t l p)
    (v : inside p r) (q : z∈r) (m : z∈[x,y]) : x∈r ∧ y∈r := by
  simp at m
  rcases m with rfl|rfl
  · exact ⟨q,v (z,true) (y,true != i) q (e true)⟩
  · exact ⟨v (z,true) (x,true != i) q (tied.reverse w e true),q⟩

theorem Scheme.empty (o : Scheme t p l u) (e : l=[]) : u=0 := by
  induction o with
  | nil => rfl
  | line k | ring k => have := k.nonempty;rw [e] at this;cases this
  | add _ _ x y =>
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp e
    rw [x a,y b,Score.zero_add]
  | perm p _ ih => exact ih (by simpa [e] using p)

theorem Scheme.two_price (o : Scheme t p l u) (w : Fit t [x,y] p) (d : stamp t h x y i)
    (g : tied p x y i) (n : h≠four) (m : l.Perm [x,y]) : u=shortList [h] := by
  induction o with
  | nil => simp at m
  | line k a => exact False.elim (locked_two d _ (m.mem_iff.mp k.ends.1) _ a)
  | ring =>
    rw [mass_perm (m.map _),List.map_cons,List.map_cons,List.map_nil,d.1,d.2.1,←short_charge,both_kinds n]
  | perm e _ ih => exact ih (e.trans m)
  | @add l r u v a b c e =>
    by_cases k : l=[]
    · rw [a.empty k,Score.zero_add];exact e (by simpa [k] using m)
    obtain ⟨z,j⟩ := List.exists_mem_of_ne_nil _ k
    have z₁ := unique (m.symm.nodup w.nd)
    obtain ⟨f,g₀⟩ := all_together g w (a.within w z₁.1) j
      (m.mem_iff.mp (List.mem_append_left _ j))
    have q : r=[] := by
      cases r with
      | nil => rfl
      | cons z r =>
        have v : z∈[x,y] := m.mem_iff.mp (List.mem_append_right _ (.head _))
        simp at v
        exact False.elim (z₁.2.2 z (v.elim (fun d => d ▸ f) (fun d => d ▸ g₀)) (.head _))
    rw [b.empty q,Score.add_zero]
    exact c (by simpa [q] using m)

end Bicolor.Phase.Labels
