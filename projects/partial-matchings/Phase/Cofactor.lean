import Phase.Open

/-! Cutting a marked directed arc to a source and a sink gives the
principal cofactor at its source, also for loops and disconnected inputs. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node
open Routing
variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v w : Node}

def sealed (l : Edges) := ∀ a∈l,∃ v,a.dst=some v
def stop (e : Edge) : Edge := {e with dst:=none}
def origin (k : Nat) (w : Node) : Jobs := [(k,w)]
def minor (l : Edges) (r : Node) := det (put (lap l) r (unit r))
def subRow (x y : Row) : Row := fun j => x j-y j
def columns (p : Node → Bool) (x : Row) : Int := sum4 (fun j => if p j then x j else 0)

theorem cols_zero (p : Node → Bool) : columns p zeroRow=0 := by simp [columns,zeroRow,sum4]

theorem cols_unit (p : Node → Bool) (v : Node) :
    columns p (unit v)=(if p v then 1 else 0) := by
  cases v <;> simp [columns,unit,sum4]

theorem cols_add (p : Node → Bool) (x y : Row) :
    columns p (plus x y)=columns p x+columns p y := by
  have g (i : Node) : (if p i then plus x y i else 0)=
      (if p i then x i else 0)+(if p i then y i else 0) := by
    split <;> simp [plus]
  simp only [columns,sum4,g]
  omega

theorem cols_sub (p : Node → Bool) (x y : Row) :
    columns p (subRow x y)=columns p x-columns p y := by
  have h : plus (subRow x y) y=x := by funext i; simp [plus,subRow]
  have := cols_add p (subRow x y) y
  rw [h] at this
  omega

theorem active_sum (b : balanced [] l) (s : sealed l) (i : Node) :
    columns (active l) (lap l i)=0 := by
  have z (t : Edges) (k : ∀ a∈t,a∈l) : columns (active l) (sigma t)=0 := by
    induction t with
    | nil => exact cols_zero _
    | cons a t ih =>
      have m := k a (.head _)
      obtain ⟨j,d⟩ := s a m
      have f : contribution a=subRow (unit a.src) (unit j) := by
        funext x;simp [subRow,unit,contribution,incoming,d,eq_comm]
      rw [sigma_cons,cols_add,ih (fun a u => k a (.tail _ u)),f,cols_sub,cols_unit,
          cols_unit,source_live m,b.live m d]
      decide
  unfold lap
  split
  · exact z _ (fun _ m => (row_iff.mp m).1)
  · rename_i h
    rw [cols_unit,if_neg h]

theorem same_cofactor (b : balanced [] l) (s : sealed l)
    (a : active l v=true) (d : active l w=true) :
    det (put (lap l) v (unit w))=minor l v := by
  let y := subRow (unit w) (unit v)
  have z : det (put (lap l) v y)=0 := by
    apply dependent_columns (active l) _ v a
    intro i
    change columns (active l) (put (lap l) v y i)=0
    by_cases g : i=v
    · simp [put,g,y,cols_sub,cols_unit,a,d]
    · simp [put,g,active_sum b s i]
  have t : plus y (unit v)=unit w := by funext j;simp [y,plus,subRow]
  rw [←t,det_linear,z,Int.zero_add];rfl

theorem stop_degree (i : Node) (e : Edge) (t : Edges) :
    degree i (stop e::t)=degree i (e::t) := by
  simp [degree,row,stop,List.filter_cons]
  split <;> rfl

theorem stop_mass (e : Edge) (t : Edges) : mass (stop e::t)=mass (e::t) := by
  simp [mass,stop_degree]

theorem cut_balanced (b : balanced [] (e::l)) (h : e.dst=some w) (k : Nat) :
    balanced (origin k w) (stop e::l) := by
  intro i
  have g := b i
  rw [stop_degree,←g]
  simp [inputs,Edge.go,stop,origin,List.filterMap_cons,h,enter_cons,enter,total]

theorem cut_matrix (e : Edge) (l : Edges) (h : e.dst=some w) :
    lap (stop e::l)=put (lap (e::l)) e.src (plus (lap (e::l) e.src) (unit w)) := by
  funext i
  have a : active (stop e::l) i=active (e::l) i := by simp [active,stop_degree]
  by_cases t : i=e.src
  · subst i
    have z := source_live (show e∈e::l from .head _)
    simp only [put,if_pos rfl,lap,a,z,if_true,row,List.filter_cons]
    funext j
    simp [sigma_cons,plus,stop,contribution,unit,incoming,h,eq_comm]
    omega
  · have r : row i (stop e::l)=row i (e::l) := by
      simp [row,List.filter_cons,stop,Ne.symm t]
    simp only [put,if_neg t,lap,a,r]

theorem cut_weight (b : balanced [] (e::l)) (s : sealed (e::l)) (h : e.dst=some w) :
    weight (stop e::l)=minor (e::l) e.src * mass (e::l) := by
  have k : e∈e::l := .head _
  rw [weight,stop_mass,cut_matrix e l h,det_linear,put_same,rootless b (List.cons_ne_nil _ _),
    Int.zero_add,same_cofactor b s (source_live k) (b.live k h)]

end Bicolor.Phase.Directed
