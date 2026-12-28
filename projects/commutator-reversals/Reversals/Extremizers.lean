import Reversals.Table25
import Reversals.Table41
import Reversals.Table59

/-! # Exact optimization on the finite tables

The coverage condition is only needed from the first tested threshold
onward. The target itself need not satisfy that threshold.
-/

namespace Reversals.Examples
open Scan

variable {n s r q : ℕ} {E : Rows} {a : Triple}

def UniqueMin (n s q : ℕ) (t : Triple) :=
  Minimizes (score n) n s q t ∧ ∀ u, Minimizes (score n) n s q u → t = u
def UniqueMax (n s q : ℕ) (t : Triple) :=
  Maximizes (score n) n s q t ∧ ∀ u, Maximizes (score n) n s q u → t = u

theorem min_bridge (he : Evaluated E n) (hc : complete E n 0 r = true)
    (hr : r ≤ q) (h : checksMin (reading E) n s q a) : UniqueMin n s q a := by
  apply min_exact
  simp only [checksMin,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    candidates_exact] at h ⊢
  refine ⟨h.1,fun w hw => ?_⟩
  rw [read_correct (agrees_score he) (covers hc hr h.1),
    read_correct (agrees_score he) (covers hc hr hw)]
  exact h.2 _ hw

theorem max_bridge (he : Evaluated E n) (hc : complete E n 0 r = true)
    (hr : r ≤ q) (h : checksMax (reading E) n s q a) : UniqueMax n s q a := by
  apply max_exact
  simp only [checksMax,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    candidates_exact] at h ⊢
  refine ⟨h.1,fun w hw => ?_⟩
  rw [read_correct (agrees_score he) (covers hc hr h.1),
    read_correct (agrees_score he) (covers hc hr hw)]
  exact h.2 _ hw

theorem minimum25 : UniqueMin 25 0 6 ⟨6,8,11⟩ :=
  min_bridge verified25 (r:=6) (by decide +kernel) le_rfl (by decide +kernel)

theorem minimum41 :
    UniqueMin 41 1 10 ⟨10,12,19⟩ ∧ UniqueMin 41 1 11 ⟨12,14,15⟩ :=
  ⟨min_bridge verified41 cover41.2 le_rfl first41.2.2.1,
   min_bridge verified41 cover41.2 (by decide) first41.2.2.2.1⟩

theorem maximum59 :
    UniqueMax 59 0 17 ⟨17,17,25⟩ ∧ UniqueMax 59 0 18 ⟨19,19,21⟩ :=
  ⟨max_bridge verified59 cover59.2 le_rfl upper59.1,
   max_bridge verified59 cover59.2 (by decide) upper59.2.1⟩

theorem mark59 :
    let f := score 59
    let l := f ⟨17,17,25⟩
    let r := f ⟨19,19,21⟩
    2097*(l-r) < 100000*(l-f T59) ∧ 100000*(l-f T59) < 2098*(l-r) := by
  have he := agrees_score verified59
  have hl := read_correct he (by decide +kernel : known rows59 ⟨17,17,25⟩ = true)
  have hr := read_correct he (by decide +kernel : known rows59 ⟨19,19,21⟩ = true)
  simp only [hl,hr,read_correct he cover59.1]
  exact position59

theorem extremizers211 (he : Evaluated rows211 211) :
    UniqueMin 211 0 62 ⟨62,62,87⟩ ∧ UniqueMin 211 0 63 ⟨64,64,83⟩ ∧
    UniqueMax 211 0 62 ⟨63,63,85⟩ ∧ UniqueMax 211 0 63 ⟨63,63,85⟩ ∧
    UniqueMin 211 1 62 ⟨62,64,85⟩ :=
  ⟨min_bridge he cover211.2 le_rfl minima211.1, min_bridge he cover211.2 (by decide) minima211.2,
   max_bridge he cover211.2 le_rfl maxima211.1, max_bridge he cover211.2 (by decide) maxima211.2,
   min_bridge he cover211.2 le_rfl distinct211.1⟩

end Reversals.Examples
