import Phase.Decomposed

/-! A residual inventory is unique up to permutation. Splitting the
two colours does not lose a single labelled occurrence. -/
namespace Bicolor.Phase.Incidence
open Routing
set_option maxHeartbeats 1400000

theorem tally_equiv {c u : List Coupon} (h : Raw.tally c=Raw.tally u) : c.Perm u := by
  apply List.perm_iff_count.mpr
  simp only [Raw.tally] at h
  obtain ⟨a,b,d,e,f,g⟩ := Short.mk.inj h
  intro i;cases i <;> omega

theorem consumed {c u : List Coupon} (h : Raw.tally c=Raw.tally u) :
    (takeOut c).Perm (takeOut u) := by
  simpa [takeOut,List.flatMap_def] using ((tally_equiv h).map used).flatten

theorem same_residual {l r s : List Tile} {c v : List Coupon}
    (e : Raw.tally c=Raw.tally v)
    (a : l.Perm (takeOut c++r)) (b : l.Perm (takeOut v++s)) : r.Perm s :=
  (List.perm_append_left_iff _).mp ((((consumed e).append_right _).symm.trans a.symm).trans b)

theorem grouped {l : List Tile} (h : bridges l=0) :
    l.Perm (l.filter (group true)++l.filter (group false)) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    have r := (entry x true).1
    have t := (counts l true).1
    change isBridge x+bridges l=0 at h
    specialize ih (by omega)
    have v : isBridge x=0 := by omega
    have p : group false x=(!group true x) := by
      cases x with
      | plain k =>
        cases k with
        | bar => simp [isBridge,Many.bridge,fragment,endpoint,Tile.L,Tile.R,Raw.K.L,Raw.K.R] at v
        | loop _ c _ | tail _ c _ => cases c <;> rfl
      | skew => simp [isBridge,Many.bridge,fragment,endpoint,Tile.L,Tile.R] at v
      | across c _ => cases c <;> rfl
    rw [List.filter_cons,List.filter_cons,p]
    cases group true x
    · exact (List.Perm.cons x ih).trans List.perm_middle.symm
    · exact .cons x ih

theorem partition (l : List Tile) : l.Perm ((parts l).1++(parts l).2) := by
  by_cases e : bridges l=0
  · simpa [parts,e] using grouped e
  · simp [parts,e]

theorem all_residuals {l r : List Tile} (h : evenSides l) {s : Short}
    (t : Listed (inspect l h) s) {cs : List Coupon} (p : l.Perm (takeOut cs++r))
    (v : Raw.tally cs=s) :
    s.p=0 ∧ r.Perm ((parts r).1++(parts r).2) ∧
    ∀ u w,indexed r u w →
      ∃ result,Exact result (record (inspect l h) s r) ∧
        (result.length:Int)*weights (inspect l h) s=
          Selection.H (inspect l h) s*value (parts r).1 u*value (parts r).2 w := by
  obtain ⟨a,b,c⟩ := after_pick h p
  rw [v] at b c
  exact ⟨(Selection.listed t).1,partition _,fun _ _ j => together _ _ a b c j⟩

end Bicolor.Phase.Incidence
