import Phase.RowPartition

/-! Half-open consecutive blocks. Zero weights give empty blocks. A given index in range has a unique partner and a unique residual index. -/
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

def skipped (f : Edge → Int) : List Edge → Edge → Int
  | [],_ => 0
  | a::L,b => if a=b then 0 else f a+skipped f L b

def slotOf (f : Edge → Int) (L : List Edge) (i : Int) (e : Edge) (j : Int) :=
  e∈L ∧ 0≤j ∧ j<f e ∧ i=skipped f L e+j

variable {f₀ : Edge → Int} {e₁ : Edge} {p₀ : Int}

theorem sum_nonnegative (o : ∀ e,e∈L → 0≤f₀ e) : 0≤total f₀ L := by
  induction L with
  | nil => exact Int.le_refl _
  | cons a L ih =>
    rw [total]
    exact Int.add_nonneg (o a (.head _)) (ih fun _ g => o _ (.tail _ g))

theorem slotOf.range (v : slotOf f₀ L j₀ e k₀) (o : ∀ e,e∈L → 0≤f₀ e) :
    0≤j₀ ∧ j₀<total f₀ L := by
  induction L generalizing j₀ with
  | nil => exact False.elim (by simpa using v.1)
  | cons a L ih =>
    obtain ⟨r,t,s,q⟩ := v
    have u := o a (.head _)
    have h : ∀ e,e∈L → 0≤f₀ e := fun _ g => o _ (.tail _ g)
    have z := sum_nonnegative h
    rw [total]
    by_cases y : a=e
    · subst a
      rw [skipped,if_pos rfl] at q
      omega
    · have g := ih (j₀:=skipped f₀ L e+k₀)
        ⟨(List.mem_cons.mp r).resolve_left (Ne.symm y),t,s,rfl⟩ h
      rw [skipped,if_neg y] at q
      omega

theorem slotOf.find (n : L.Nodup) (o : ∀ e,e∈L → 0≤f₀ e)
    (l : 0≤j₀) (h : j₀<total f₀ L) : ∃ e j,slotOf f₀ L j₀ e j := by
  induction L generalizing j₀ with
  | nil => rw [total] at h;omega
  | cons a L ih =>
    obtain ⟨d,p⟩ := List.nodup_cons.mp n
    rw [total] at h
    by_cases b : j₀<f₀ a
    · exact ⟨a,j₀,.head _,l,b,by simp [skipped]⟩
    · obtain ⟨e,k,g,t,q,m⟩ := ih p (fun _ u => o _ (.tail _ u)) (j₀:=j₀-f₀ a)
        (by omega) (by omega)
      have v : a≠e := by intro y;subst a;exact d g
      exact ⟨e,k,.tail _ g,t,q,by rw [skipped,if_neg v];omega⟩

theorem slotOf.only (n : L.Nodup) (o : ∀ e,e∈L → 0≤f₀ e)
    (u : slotOf f₀ L j₀ e k₀) (v : slotOf f₀ L j₀ e₁ p₀) :
    e=e₁ ∧ k₀=p₀ := by
  induction L generalizing j₀ with
  | nil => exact False.elim (by simpa using u.1)
  | cons a L ih =>
    have next : ∀ b,b∈L → 0≤f₀ b := fun _ k => o _ (.tail _ k)
    have left {z : Edge} {r : Int} (s : slotOf f₀ (a::L) j₀ z r) (d : a=z) :
        j₀=r ∧ j₀<f₀ a := by
      subst z
      rw [slotOf,skipped,if_pos rfl,Int.zero_add] at s
      exact ⟨s.2.2.2,by rw [s.2.2.2];exact s.2.2.1⟩
    have right {z : Edge} {r : Int} (s : slotOf f₀ (a::L) j₀ z r) (d : a≠z) :
        slotOf f₀ L (j₀-f₀ a) z r := by
      obtain ⟨t,r₁,r₂,r₃⟩ := s
      rw [skipped,if_neg d] at r₃
      exact ⟨(List.mem_cons.mp t).resolve_left (Ne.symm d),r₁,r₂,by omega⟩
    by_cases h : a=e <;> by_cases k : a=e₁
    · exact ⟨h.symm.trans k,(left u h).1.symm.trans (left v k).1⟩
    · have := (left u h).2
      have := ((right v k).range next).1
      omega
    · have := (left v k).2
      have := ((right u h).range next).1
      omega
    · exact ih (List.nodup_cons.mp n).2 next (right u h) (right v k)

end
end Bicolor.Phase.Original
