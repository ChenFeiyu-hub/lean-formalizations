import Phase.Schedules

/-! Small integer determinant. Rows with no incoming or outgoing labelled
arc are represented by a single diagonal 1. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node

set_option maxHeartbeats 4000000
abbrev Row := Node → Int
abbrev Matrix := Node → Row
def zeroRow : Row := fun _ => 0
def plus (a b : Row) : Row := fun x => a x+b x
def unit (v : Node) : Row := fun j => if j=v then 1 else 0
def diag : Matrix := unit
def put (m : Matrix) (u : Node) (x : Row) : Matrix := fun i => if i=u then x else m i
def tr (m : Matrix) : Matrix := fun i j => m j i
def det (m : Matrix) : Int :=
    m rf rf*m rg rg*m bf bf*m bg bg
  - m rf rf*m rg rg*m bf bg*m bg bf
  - m rf rf*m rg bf*m bf rg*m bg bg
  + m rf rf*m rg bf*m bf bg*m bg rg
  + m rf rf*m rg bg*m bf rg*m bg bf
  - m rf rf*m rg bg*m bf bf*m bg rg
  - m rf rg*m rg rf*m bf bf*m bg bg
  + m rf rg*m rg rf*m bf bg*m bg bf
  + m rf rg*m rg bf*m bf rf*m bg bg
  - m rf rg*m rg bf*m bf bg*m bg rf
  - m rf rg*m rg bg*m bf rf*m bg bf
  + m rf rg*m rg bg*m bf bf*m bg rf
  + m rf bf*m rg rf*m bf rg*m bg bg
  - m rf bf*m rg rf*m bf bg*m bg rg
  - m rf bf*m rg rg*m bf rf*m bg bg
  + m rf bf*m rg rg*m bf bg*m bg rf
  + m rf bf*m rg bg*m bf rf*m bg rg
  - m rf bf*m rg bg*m bf rg*m bg rf
  - m rf bg*m rg rf*m bf rg*m bg bf
  + m rf bg*m rg rf*m bf bf*m bg rg
  + m rf bg*m rg rg*m bf rf*m bg bf
  - m rf bg*m rg rg*m bf bf*m bg rf
  - m rf bg*m rg bf*m bf rf*m bg rg
  + m rf bg*m rg bf*m bf rg*m bg rf

theorem det_diag : det diag=1 := by decide

theorem put_same (m : Matrix) (u : Node) : put m u (m u) = m := by
  funext i;unfold put;split <;> simp_all

theorem det_linear (m : Matrix) (u : Node) (x y : Row) :
    det (put m u (plus x y))=det (put m u x)+det (put m u y) := by
  cases u <;> simp [det,put,plus,Int.add_mul,Int.mul_add] <;> omega

theorem det_zero (m : Matrix) (u : Node) : det (put m u zeroRow) = 0 := by
  have h := det_linear m u zeroRow zeroRow
  have e : plus zeroRow zeroRow=zeroRow := rfl
  rw [e] at h
  omega

theorem repeated (m : Matrix) (u v : Node) (e : u≠v) :
    det (put m u (m v))=0 := by
  cases u <;> cases v <;> first | contradiction | skip
  all_goals simp [det,put,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] <;> omega

theorem transpose_det (m : Matrix) : det (tr m)=det m := by
  simp only [tr,det,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem single_column (m : Matrix) (v : Node) (x y : Row)
    (h : ∀ i,i≠v → m i v=0) (e : x v=y v) :
    det (put m v x)=det (put m v y) := by
  cases v with
  | rf =>
    simp [det,put,h rg (by decide),h bf (by decide),h bg (by decide),e]
  | rg =>
    simp [det,put,h rf (by decide),h bf (by decide),h bg (by decide),e]
  | bf =>
    simp [det,put,h rf (by decide),h rg (by decide),h bg (by decide),e]
  | bg =>
    simp [det,put,h rf (by decide),h rg (by decide),h bf (by decide),e]

def sum4 (f : Node → Int) := f rf+f rg+f bf+f bg

def restricted (p : Node → Bool) (m : Matrix) (i : Node) := if p i then m i else zeroRow

theorem dependent_rows (p : Node → Bool) (m : Matrix) (u : Node)
    (e : p u=true) (h : ∀ j, sum4 (fun i => if p i then m i j else 0)=0) : det m=0 := by
  let r := restricted p m
  have all : plus (plus (plus (r rf) (r rg)) (r bf)) (r bg)=zeroRow := by
    funext j
    specialize h j
    have q (i : Node) : r i j = if p i then m i j else 0 := by
      unfold r restricted;split <;> rfl
    simpa only [sum4,plus,q,zeroRow] using h
  have z := det_zero m u
  rw [←all,det_linear,det_linear,det_linear] at z
  have k (i : Node) : det (put m u (r i))=if i=u then det m else 0 := by
    by_cases t : i=u
    · subst i;simp [r,restricted,e,put_same]
    unfold r restricted
    rw [if_neg t]
    split
    · exact repeated m u i (Ne.symm t)
    · exact det_zero m u
  rw [k,k,k,k] at z
  cases u <;> simpa using z

theorem dependent_columns (p : Node → Bool) (m : Matrix) (u : Node)
    (e : p u=true) (h : ∀ i, sum4 (fun j => if p j then m i j else 0)=0) : det m=0 := by
  rw [←transpose_det]
  exact dependent_rows p (tr m) u e h

end Bicolor.Phase.Directed
