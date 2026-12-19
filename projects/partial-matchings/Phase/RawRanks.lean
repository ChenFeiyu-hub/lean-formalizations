import Phase.PartnerOrder

/-! For an exact family of prefix counts, the consecutive block algorithm is a bijection between a half-open integer interval and the actual tables. -/
namespace Bicolor.Phase.Original
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Labels
open Raw (S G D P Edge U E Parts ends bonds holes agrees tag solid post ga gc d0 da zd dp db sym holes_app holes_row bonds_app Problem links Bij full)
noncomputable section

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
  {f : Nat → Piece} {m : Problem} {w : Locked m} {A : Data w} {e : Edge}
  {es ds : List Edge} {σ τ : Nat → Nat} {h : Short}

variable {V : (Nat → Nat) → (Nat → Nat) → Prop}
  {K : Locked m → Prop} {Y : Locked m → Int} {x₀ : S} {L : List Edge}
  {j₀ k₀ n₀ : Int}

variable {tail : List S} {e₁ : Edge} {p₀ : Int}

theorem numbered.unfold_next (q : questions w=x₀::tail) (u : numbered V Y w j₀ es) :
    ∃ e j,slotOf (sizes Y w) (choices w x₀) j₀ e j ∧ numbered V Y (child w e) j es := by
  cases u with
  | last r _ => rw [q_empty.mpr r] at q;cases q
  | next t m v => rw [t] at q;cases q;exact ⟨_,_,m,v⟩

theorem numbered.table_unique (g : Counts K V Y) (h : K w)
    (u : numbered V Y w j₀ es) (v : numbered V Y w j₀ ds) : es=ds := by
  induction u generalizing ds with
  | last n t => exact family_unique n t (v.valid g h).1
  | next a p _ ih =>
    obtain ⟨e,j,f,r⟩ := v.unfold_next a
    obtain ⟨rfl,rfl⟩ := slotOf.only (distinct_choices _ _) (g.rows_ok h a) p f
    exact ih (g.step _ h _ (selected_free a p.1)) r

theorem numbered.index_unique (g : Counts K V Y) (h : K w)
    (u : numbered V Y w j₀ es) (v : numbered V Y w k₀ es) : j₀=k₀ := by
  induction u generalizing k₀ with
  | last n t =>
    have b := (v.valid g h).2
    rw [g.one h n t] at b
    omega
  | next a p q ih =>
    obtain ⟨e,j,f,r⟩ := v.unfold_next a
    have c := g.step _ h _ (selected_free a p.1)
    have d := g.step _ h _ (selected_free a f.1)
    have y := family_one (q_mem a) (choice_mem p.1) (choice_mem f.1) (q.valid g c).1 (r.valid g d).1
    subst e
    rw [p.2.2.2,f.2.2.2,ih c r]

theorem Counts.select (g : Counts K V Y) (h : K w) (r : 0≤j₀ ∧ j₀<Y w) :
    ∃ es,numbered V Y w j₀ es := by
  generalize hn : w.left.length = n
  induction n using Nat.strongRecOn generalizing w j₀ with
  | ind n ih =>
    cases t : questions w with
    | nil =>
      obtain ⟨es,b⟩ := (has_table (g.counts w h)).mpr (by omega)
      have a := q_empty.mp t
      have := g.one h a b
      have z : j₀=0 := by omega
      exact ⟨es,z.symm ▸ numbered.last a b⟩
    | cons x l =>
      rw [←g.sum_ordered h t] at r
      obtain ⟨e,j,v⟩ := slotOf.find (distinct_choices _ _) (g.rows_ok h t) r.1 r.2
      have f := selected_free t v.1
      obtain ⟨es,b⟩ := ih _ (hn ▸ shorter f) (g.step _ h _ f)
        (j₀:=j) ⟨v.2.1,v.2.2.1⟩ rfl
      exact ⟨es,numbered.next t v b⟩

theorem Counts.rank (g : Counts K V Y) (h : K w) (r : family V w es) :
    ∃ j,numbered V Y w j es := by
  generalize hn : w.left.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases t : questions w with
    | nil => exact ⟨_,numbered.last (q_empty.mp t) r⟩
    | cons x l =>
      have z := r
      obtain ⟨σ,τ,v,_,a⟩ := z
      obtain ⟨e,b,k⟩ := row_covers (q_mem t) v
      have f := option_free (q_mem t) b
      have o := g.step _ h _ f
      obtain ⟨j,p⟩ := ih _ (hn ▸ shorter f) o ((family_child f).mpr ⟨r,by rw [a];exact k⟩) rfl
      have s := (p.valid g o).2
      exact ⟨_,numbered.next t ⟨(c_perm _ _).mem_iff.mpr b,s.1,s.2,rfl⟩ p⟩

def ranked (Y : Locked m → Int) (w : Locked m) (P : List Edge → Prop)
    (R : Int → List Edge → Prop) :=
  (∀ j es,R j es → P es ∧ 0≤j ∧ j<Y w) ∧
  (∀ j,0≤j → j<Y w → ∃ es,R j es ∧ ∀ ds,R j ds → ds=es) ∧
  (∀ es,P es → ∃ j,R j es ∧ ∀ k,R k es → k=j)

theorem Counts.bijection (g : Counts K V Y) (h : K w) :
    ranked Y w (family V w) (numbered V Y w) := by
  refine ⟨fun _ _ v => v.valid g h,?_,?_⟩
  · intro j a b
    obtain ⟨es,u⟩ := g.select h ⟨a,b⟩
    exact ⟨es,u,fun _ v => v.table_unique g h u⟩
  · intro es a
    obtain ⟨j,u⟩ := g.rank h a
    exact ⟨j,u,fun _ v => v.index_unique g h u⟩

end
end Bicolor.Phase.Original
