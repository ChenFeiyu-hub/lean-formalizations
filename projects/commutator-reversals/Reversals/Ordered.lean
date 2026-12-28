import Reversals.Queries

/-! # Querying in order

Only the first b feasible lengths of a known list are queried.
Entries past the end are padded with a known zero. -/

noncomputable section
namespace Reversals.Queries
open Cutoff Finset
open scoped Classical
variable {b n i d k l : ℕ}
set_option maxHeartbeats 900000

def past (n i d b k : ℕ) (j : Fin b) :=
  if Valid n i d j.val then reply n i d k (Cutoff.length i d j.val) else 0

theorem detects (hk : Valid n i d k) (hl : Valid n i d l) (hlt : k < l) :
    past n i d b k ≠ past n i d b l ↔ k < b := by
  constructor
  · intro h
    by_contra! he
    apply h
    funext j
    have hj : Valid n i d j.val := hk.earlier (by omega)
    have off (u : ℕ) (hu : Valid n i d u) (hu' : b ≤ u) :
        reply n i d u (Cutoff.length i d j.val) = 0 := by
      by_contra hn
      have := single n i d _ j.val (listed.mpr hj) u (listed.mpr hu)
        ((nonzero hj).mpr (Or.inl rfl)) hn
      omega
    simp only [past,off _ hk he,off _ hl (by omega)]
  intro hb he
  have hh := congrFun he (⟨k,hb⟩ : Fin b)
  simp only [past,if_pos hk] at hh
  have hu := (nonzero (q:=Cutoff.length i d k) hk).mpr (Or.inl rfl)
  rw [hh] at hu
  exact hlt.ne (single n i d _ k (listed.mpr hk) l (listed.mpr hl)
    ((nonzero hk).mpr (Or.inl rfl)) hu)

def InOrder (n i d b : ℕ) : Prop :=
  ∃ rule : (Fin b → ℕ) → Sign, ∀ k, Valid n i d k →
    rule (past n i d b k) = answer n i d k

def expense (n i d : ℕ) :=
  ((range n).filter fun k => Valid n i d (k+1) ∧
    answer n i d k ≠ answer n i d (k+1)).sup fun j => j+1

theorem ordered (n i d b : ℕ) : InOrder n i d b ↔ expense n i d ≤ b := by
  rw [expense,Finset.sup_le_iff]
  constructor
  · rintro ⟨rule,hr⟩ k hk
    obtain ⟨_,hv,he⟩ := mem_filter.mp hk
    have hk' := hv.earlier (k:=k) (by omega)
    apply (detects (b:=b) hk' hv (by omega)).mp
    intro h
    exact he ((hr k hk').symm.trans ((congrArg rule h).trans (hr _ hv)))
  intro h
  have aux (k l : ℕ) (hk : Valid n i d k) (hl : Valid n i d l) (hkl : k ≤ l)
      (he : past n i d b k = past n i d b l) : answer n i d k = answer n i d l := by
    by_contra hn
    obtain ⟨j,hj,hj',hs⟩ := switch (f:=answer n i d) hkl hn
    have hjn : j < n := by unfold Valid Cutoff.length at hl; omega
    have hv := h j (mem_filter.mpr ⟨mem_range.mpr hjn,hl.earlier hj',hs⟩)
    exact (detects (b:=b) hk hl (by omega)).mpr (by omega) he
  let P := fun x k => Valid n i d k ∧ past n i d b k = x
  refine ⟨fun x => if he : ∃ k, P x k then answer n i d he.choose else (false,false),?_⟩
  intro k hk
  have he : ∃ j, P (past n i d b k) j := ⟨k,hk,rfl⟩
  simp only [dif_pos he]
  obtain ⟨hj,hx⟩ := he.choose_spec
  rcases le_total he.choose k with hle|hle
  · exact aux _ _ hj hk hle hx
  exact (aux _ _ hk hj hle hx.symm).symm

end Reversals.Queries
end
