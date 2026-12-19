import Phase.Det4

/-! Out-Laplacian, with the temporary root deleted. The diagonal of a
zero-degree vertex is padded by 1, even when only one vertex is used. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node
open Routing
variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v w : Node}

def degree (v : Node) (l : Edges) := (row v l).length
def enter (v : Node) (q : Jobs) := total (fun x : Job => unit v x.2) q
def incoming (v : Node) (e : Edge) : Int := if e.dst=some v then 1 else 0
def balanced (q : Jobs) (l : Edges) := ∀ i,enter i (inputs q l)=↑(degree i l)
def contribution (e : Edge) : Row := fun j => unit j e.src-incoming j e
def sigma (l : Edges) : Row := fun j => total (fun e => contribution e j) l
def active (l : Edges) (i : Node) : Bool := decide (0<degree i l)
def lap (l : Edges) : Matrix :=
  fun i => if active l i then sigma (row i l) else unit i

theorem enter_cons (u : Job) (q : Jobs) (v : Node) :
    enter v (u::q)=unit v u.2+enter v q := rfl

theorem enter_inputs (v : Node) (q : Jobs) (l : Edges) :
    enter v (inputs q l)=enter v q+total (incoming v) l := by
  have g (k : Jobs) : enter v (q++k)=enter v q+enter v k := by
    induction q with
    | nil => simp [enter,total]
    | cons a q ih => rw [List.cons_append,enter_cons,ih,enter_cons,Int.add_assoc]
  rw [inputs,g]
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : a.dst with
    | none => simp only [List.filterMap_cons,Edge.go,h,Option.map_none,total]
              simp [ih,incoming,h]
    | some i =>
      simp only [List.filterMap_cons,Edge.go,h,Option.map_some,enter_cons,total,ih]
      simp [unit,incoming,h,enter_cons,ih]

theorem incoming_nonneg (v : Node) (l : Edges) : 0≤total (incoming v) l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih => rw [total];unfold incoming at *;split <;> omega

theorem enter_nonneg (v : Node) (q : Jobs) : 0≤enter v q := by
  induction q with
  | nil => exact Int.le_refl 0
  | cons a q ih => rw [enter_cons];unfold unit;split <;> omega

theorem arrives (h : e∈l) (t : e.dst=some v) : 1≤total (incoming v) l := by
  rw [total_perm _ (List.perm_cons_erase h),total,show incoming v e=1 by simp [incoming,t]]
  have := incoming_nonneg v (l.erase e)
  omega

theorem balanced.live (h : balanced q l) (k : e∈l) (s : e.dst=some v) :
    active l v=true := by
  have a := h v
  rw [enter_inputs] at a
  have := arrives k s
  have := enter_nonneg v q
  simp [active];omega

theorem balanced.busy (h : balanced (u::q) l) : 0<degree u.2 l := by
  have a := h u.2
  rw [show inputs (u::q) l=u::inputs q l from rfl,enter_cons,show unit u.2 u.2=1 by simp [unit]] at a
  have := enter_nonneg u.2 (inputs q l)
  omega

theorem balanced.lonely (h : balanced (u::q) l) (d : degree u.2 l=1)
    (k : e∈l) : e.dst≠some u.2 := by
  intro t
  have a := h u.2
  rw [enter_inputs,enter_cons,show unit u.2 u.2=1 by simp [unit]] at a
  have := arrives k t
  have := enter_nonneg u.2 q
  omega

theorem degree_erase (h : e∈l) (w : Node) :
    degree w l=degree w (l.erase e)+(if e.src=w then 1 else 0) := by
  unfold degree row
  rw [((List.perm_cons_erase h).filter _).length_eq]
  by_cases t : e.src=w <;> simp [List.filter_cons,t]

theorem source_live (h : e∈l) : active l e.src=true := by
  have a := degree_erase h e.src
  apply decide_eq_true
  rw [a,if_pos rfl];omega

theorem balanced.step (h : balanced (u::q) l) (k : e∈l) (t : e.src=u.2) :
    balanced (next e q) (l.erase e) := by
  intro i
  have b := h i
  rw [show inputs (u::q) l=u::inputs q l from rfl,enter_cons,
      degree_erase k,t] at b
  unfold enter unit at b
  rw [total_perm _ (next_perm k q)] at b
  unfold enter unit
  by_cases v : u.2=i <;> simp [v] at b <;> omega

theorem sigma_cons (e : Edge) (l : Edges) :
    sigma (e::l)=plus (contribution e) (sigma l) := rfl

theorem sigma_perm {t : Edges} (p : l.Perm t) : sigma l=sigma t := by
  funext j;exact total_perm _ p

theorem rest (k : e∈l) (d : e.src≠w) :
    (row w l).Perm (row w (l.erase e)) := by
  simpa [List.filter_cons,d,row] using
    (List.perm_cons_erase k).filter (fun a => a.src==w)

theorem shrink (k : e∈l) :
    sigma (row e.src l)=plus (contribution e) (sigma (row e.src (l.erase e))) := by
  unfold row
  rw [sigma_perm ((List.perm_cons_erase k).filter _)]
  simp [List.filter_cons,sigma_cons]

theorem erase_lap (k : e∈l) :
    lap (l.erase e)=put (lap l) e.src (lap (l.erase e) e.src) := by
  funext j
  by_cases t : j=e.src
  · simp [put,t]
  have p := rest k (Ne.symm t)
  simp only [put,if_neg t,lap,active,degree,p.length_eq,sigma_perm p]

theorem sigma_det (m : Matrix) (v : Node) (l : Edges) :
    total (fun e => det (put m v (contribution e))) l=det (put m v (sigma l)) := by
  induction l with
  | nil => exact (det_zero m v).symm
  | cons a l ih => rw [sigma_cons,det_linear,total,ih]

end Bicolor.Phase.Directed
