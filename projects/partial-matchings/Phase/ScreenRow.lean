import Phase.PartnerBlocks

/-! Exact marginal and complement at the current price, together with the tests for occurrence in some or every minimum table. -/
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

variable {d₀ : Int} {x₀ : S}

theorem has_table {P : List Edge → Prop} {n : Int} (c : Count P n) :
    (∃ es,P es) ↔ 0<n := by
  obtain ⟨L,d,rfl⟩ := c
  constructor
  · rintro ⟨es,g⟩
    have := List.length_pos_of_mem ((d.covers es).mpr g)
    omega
  · intro k
    obtain ⟨es,t⟩ := List.exists_mem_of_ne_nil L (by intro v;rw [v] at k;simp at k)
    exact ⟨_,(d.covers _).mp t⟩

theorem except_iff (x : x₀∈w.left) (v : e∈options w x₀) (r : w.respects σ τ) :
    (∃ f,f∈(options w x₀).erase e ∧ f∈links m σ τ) ↔ e∉links m σ τ := by
  constructor
  · rintro ⟨f,a,b⟩ j
    obtain ⟨q,u⟩ := (options_nd w x₀).mem_erase_iff.mp a
    exact q (row_unique r.1 u v b j)
  · intro j
    obtain ⟨f,a,b⟩ := row_covers x r
    exact ⟨_,(options_nd w x₀).mem_erase_iff.mpr ⟨fun h => j (h ▸ b),a⟩,b⟩

theorem without_iff (x : x₀∈w.left) (v : e∈options w x₀) :
    selected w d₀ ((options w x₀).erase e) es ↔ atPrice w d₀ es ∧ e∉es := by
  constructor
  · rintro ⟨⟨σ,τ,h,rfl,g⟩,j⟩
    exact ⟨⟨_,_,h,rfl,g⟩,(except_iff x v h).mp j⟩
  · rintro ⟨⟨σ,τ,h,rfl,g⟩,j⟩
    exact ⟨⟨_,_,h,rfl,g⟩,(except_iff x v h).mpr j⟩

theorem complement (x : x₀∈w.left) (v : e∈options w x₀) :
    Count (fun es => whole (setup w) es ∧ e∉es)
      (amount w - mass w (setup w).value e) := by
  have c := selected_count x ((options_nd w x₀).erase e) List.erase_subset
    (d₀:=(setup w).value) (fun _ h => price_step (option_free x (List.mem_of_mem_erase h)))
  have i := total_perm (mass w (setup w).value) (List.perm_cons_erase v)
  rw [row_sum x,total] at i
  have k : amount w-mass w (setup w).value e=
      total (mass w (setup w).value) ((options w x₀).erase e) := by omega
  rw [k]
  exact c.congr (fun _ => without_iff x v)

/-- A single named candidate, with prior pins allowed. All counts are
taken at the current optimum, even when the candidate raises the price. -/
theorem screen (g : free w e) :
    let d := (setup w).value
    let n := mass w d e
    d≤floorAt w e ∧
    Count (fun es => whole (setup w) es ∧ e∈es) n ∧
    Count (fun es => whole (setup w) es ∧ e∉es) (amount w-n) ∧
    ((∃ es,whole (setup w) es ∧ e∈es) ↔ floorAt w e=d) ∧
    ((∀ es,whole (setup w) es → e∈es) ↔ n=amount w) := by
  intro d n
  have b : Count (fun es => whole (setup w) es ∧ e∈es) n := block_count g (price_step g)
  have c := complement g.1 ((option_iff (w:=w) _ e).mpr ⟨rfl,g.2⟩)
  refine ⟨price_step g,b,c,?_,?_⟩
  · rw [has_table b]
    unfold n mass
    split
    next h => exact ⟨fun _ => h,fun _ => amount_pos _⟩
    next h => exact ⟨fun t => by omega,fun e => (h e).elim⟩
  · constructor
    · intro h
      have z := Count.zero (P:=fun es => whole (setup w) es ∧ e∉es)
        (fun v a => a.2 (h v a.1))
      have m : amount w-n=0 := c.unique z
      omega
    · intro h es p
      by_cases k : e∈es
      · exact k
      · have l : 0<amount w-n := (has_table c).mp ⟨es,p,k⟩
        omega

end
end Bicolor.Phase.Original
