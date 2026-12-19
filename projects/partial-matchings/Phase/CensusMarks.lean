import Phase.Duo

/-! Reading marked frequencies from any actual component decomposition. In the all-unassigned four-cycle case no pair is counted as a coupon. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

theorem drop_two (v : x∈l) (w : y∈l) (z : x≠y) :
    l.Perm ([x,y]++(l.erase x).erase y) :=
  (List.perm_cons_erase v).trans (.cons _ (List.perm_cons_erase ((List.mem_erase_of_ne z.symm).mpr w)))

theorem stamp.cost (n : h≠four) : (shortList [h]).k+(shortList [h]).v=1 := by
  cases h <;> (try contradiction) <;> decide

theorem no_marks (w : Fit t s p) (o : Scheme t p l u) (n : l.Nodup)
    (m : l⊆s) (z : u.k+u.v=0) (h : Coupon) : freq t p h l=0 := by
  apply freq_empty
  rintro x b ⟨v,y,i,d,a⟩
  have e : y∈l := o.within w n (x,false) (y,false != i) b (a false)
  have g := drop_two b e d.diff
  have q := w.limit m n (o.within w n)
  have j : tied (cut p l) x y i := fun k => ⟨b,a k⟩
  have k := (tied.contains q j).1
  have f := q.perm g
  obtain ⟨r,t,u,y₀,eq⟩ := ((o.mono localize).perm g).divide f k
  have R := (f.split k).1
  have j' : tied (cut (cut p l) [x,y]) x y i := fun m => ⟨.head _,j m⟩
  have e₁ := u.two_price R d j' v (.refl _)
  rw [eq,e₁,Score.add_k,Score.add_v] at z
  have := stamp.cost v
  have := y₀.bounds
  omega

theorem actual_pair (w : Fit t s p) (o : Scheme t p l u) (n : l.Nodup)
    (m : l⊆s) (z : (l.map t).Perm (used h)) (v : h≠four) (i : k₀≠four) :
    freq t p k₀ l=[h].count k₀ := by
  rw [both_kinds v] at z
  obtain ⟨r,b,e⟩ := order_by z
  obtain ⟨x,y,rfl⟩ : ∃ x y,r=[x,y] := by
    have len := congrArg List.length e
    rw [List.length_map] at len
    cases r with
    | nil => simp at len
    | cons x r =>
      cases r with
      | nil => simp at len
      | cons y r =>
        cases r with
        | nil => exact ⟨_,_,rfl⟩
        | cons => simp at len
  obtain ⟨a,g⟩ := List.cons.inj e
  have j := (List.cons.inj g).1
  have q := (w.limit m n (o.within w n)).perm b
  obtain ⟨c,d,t⟩ := read_stamp q a j
  rw [←freq_cut,freq_perm b,←q.own,(tied.contains q t).2]
  exact freq_pair d v i

def census (t : Nat → Tile) (p : Contact) (l : List Nat) (cs : List Coupon) :=
  ∀ h,h≠four → freq t p h l=cs.count h

theorem Scheme.census_all (o : Scheme t p l u) (w : Fit t s p) (n : l.Nodup)
    (m : l⊆s) (g : regular (l.map t)) :
    ∃ cs r i j,(l.map t).Perm (takeOut cs++r) ∧ Rem r i j ∧
      u=shortList cs+Score.rest i j ∧ (four∉cs → census t p l cs) := by
  induction o with
  | nil => exact ⟨[],[],0,0,.nil,.nil,rfl,fun _ _ _ => rfl⟩
  | line k a b =>
    have o := Scheme.line k a b
    exact ⟨[],_,_,_,.refl _,.line (a ▸ b ▸ k.trail w),Score.zero_add _ |>.symm,
      fun _ h _ => no_marks w o n m rfl h⟩
  | @ring l a b k e =>
    have o := Scheme.ring (t:=t) k e
    by_cases c : mass (l.map t)=2 ∨ mass (l.map t)=4
    · obtain ⟨h,d⟩ := recognize (k.circle w e) g c
      refine ⟨[h],[],0,0,by simpa [takeOut] using d,.nil,?_,?_⟩
      · rw [mass_perm d,short_charge]
        exact (Score.add_zero _).symm
      · intro j x k
        exact actual_pair w o n m d (fun h => j (by rw [h];simp)) k
    · have eq : Score.circle (mass (l.map t))=Score.rest 0 1 := by
        unfold Score.circle;rw [if_neg (fun h => c (.inl h)),if_neg (fun h => c (.inr h))]
      exact ⟨[],_,_,_,.refl _,.ring (k.circle w e),eq.trans (Score.zero_add _).symm,
        fun _ h _ => no_marks w o n m (by rw [eq];rfl) h⟩
  | perm e _ ih =>
    obtain ⟨c,r,i,j,v,b,k,o⟩ := ih (e.symm.nodup n) (fun _ h => m (e.mem_iff.mp h))
      (fun _ u => g _ ((e.map t).mem_iff.mp u))
    exact ⟨c,r,i,j,(e.symm.map t).trans v,b,k,fun x h z => (freq_perm e.symm).trans (o x h z)⟩
  | add _ _ x y =>
    rw [List.map_append] at g ⊢
    obtain ⟨cs,a,i,j,v,b,k,o⟩ := x (unique n).1 (fun _ h => m (List.mem_append_left _ h)) g.part.1
    obtain ⟨ds,c,d,e,z,j₁,k₁,o₁⟩ := y (unique n).2.1 (fun _ h => m (List.mem_append_right _ h)) g.part.2
    refine ⟨cs++ds,_,_,_,by rw [takeOut,List.flatMap_append];exact (v.append z).trans (Raw.regroup _ _ _ _),
      b.add j₁,?_,?_⟩
    · rw [k,k₁,short_append];apply Score.ext <;> simp [Score.rest] <;> omega
    · intro n h u
      rw [freq_join,List.count_append,o (fun e => n (List.mem_append_left _ e)) h u,
        o₁ (fun e => n (List.mem_append_right _ e)) h u]

end Bicolor.Phase.Labels
