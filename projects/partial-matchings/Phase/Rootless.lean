import Phase.Laplacian

/-! With no outstanding source, a nonempty balanced residual can only
consist of circuits. Its unrooted padded determinant vanishes. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node
open Routing
variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v w : Node}

theorem allowed (l : Edges) (i j : Node) :
    (if active l i then lap l i j else 0)=sigma (row i l) j := by
  cases h : active l i with
  | true => simp [lap,h]
  | false =>
    have a : row i l=[] := List.eq_nil_of_length_eq_zero (by
      simpa [active,degree] using h)
    simp [h,a,sigma,total]

theorem rows_sum (l : Edges) (v : Node) :
    sum4 (fun i => sigma (row i l) v)=total (fun e => contribution e v) l := by
  induction l with
  | nil => simp [sum4,sigma,row,total]
  | cons a l ih =>
    rw [total,←ih]
    cases s : a.src <;> simp [sum4,row,List.filter_cons,s,sigma_cons,plus] <;> omega

theorem contribution_sum (l : Edges) (v : Node) :
    total (fun e => contribution e v) l=(degree v l:Int)-total (incoming v) l := by
  induction l with
  | nil => simp [degree,row,total]
  | cons a l ih =>
    rw [total,ih,total]
    by_cases h : a.src=v <;>
      simp [degree,row,List.filter_cons,h,contribution,unit] <;> omega

theorem rootless (h : balanced [] l) (ne : l≠[]) : det (lap l)=0 := by
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil l ne
  apply dependent_rows (active l) _ a.src (source_live m)
  intro j
  have z := h j
  rw [enter_inputs,show enter j []=0 from rfl,Int.zero_add] at z
  simp only [allowed,rows_sum,contribution_sum,z,Int.sub_self]

theorem no_entry (t : ∀ a∈l,a.dst≠some v) (w : Node) (ne : w≠v) :
    lap l w v=0 := by
  unfold lap
  split
  · have z (s : Edges) (h : ∀ a∈s,a∈l ∧ a.src=w) : sigma s v=0 := by
      induction s with
      | nil => rfl
      | cons a s ih =>
        obtain ⟨m,d⟩ := h _ (.head _)
        rw [sigma_cons,plus,ih (fun x p => h x (.tail _ p))]
        simp [contribution,unit,incoming,t a m,d,ne]
    exact z _ (fun _ m => row_iff.mp m)
  · simp [unit,Ne.symm ne]

theorem unit_case (h : balanced (u::q) l) (d : degree u.2 l=1)
    (p : e∈row u.2 l) : det (lap (l.erase e))=det (lap l) := by
  obtain ⟨k,s⟩ := row_iff.mp p
  have z : degree u.2 (l.erase e)=0 := by
    rw [degree_erase k,if_pos s] at d;omega
  have b : active (l.erase e) u.2=false := by simp [active,z]
  have a : active l u.2=true := by simp [active,d]
  have w : row u.2 (l.erase e)=[] := List.eq_nil_of_length_eq_zero z
  have y := shrink k
  rw [s,w] at y
  have r : lap (l.erase e) u.2 u.2=lap l u.2 u.2 := by
    simp only [lap,b,a,Bool.false_eq_true,if_false,if_true,y,plus]
    simp [contribution,unit,incoming,h.lonely d k,sigma,total,s]
  rw [erase_lap k,s]
  exact (single_column _ _ _ _ (no_entry (fun _ m => h.lonely d m)) r).trans
    (congrArg det (put_same _ _))

theorem branching (k : e∈l) (d : 1<degree e.src l) :
    det (lap l)=det (lap (l.erase e))+det (put (lap l) e.src (contribution e)) := by
  have r : active (l.erase e) e.src=true := by
    rw [degree_erase k,if_pos rfl] at d
    simp [active];omega
  have a : lap l e.src=plus (contribution e) (lap (l.erase e) e.src) := by
    simp [lap,source_live k,r,shrink k]
  rw [erase_lap k,Int.add_comm,←det_linear,←a,put_same]

end Bicolor.Phase.Directed
