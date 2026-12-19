import Phase.Named

/-! Per-state net flow read from the two physical addresses. -/
namespace Bicolor.Phase.Incidence
open Directed Directed.Node Routing
open Reading (Choice)
set_option maxHeartbeats 1500000

def atom (v : Node) (u : Option Node) : Int := if u=some v then 1 else 0
def imbalance (v : Node) (w : Bool → Option Node) (b : Bool) :=
  atom v (w b)-atom (opposite v) (w (!b))
def net (r : Bool) (w : Bool → Option Node) (b : Bool) :=
  if r then imbalance rf w b+imbalance rg w b else imbalance bf w b+imbalance bg w b

namespace Board
variable (d : Board) (a : Choice) (v : Node)
theorem in_flux (s : List Nat) :
    total (fun x => atom v (d.pin x (a x))) s=
      enter v (s.filterMap (d.arrive a)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [total,ih]
    cases w : d.pin i (a i) with
    | none => rw [List.filterMap_cons_none (show d.arrive a i=none by simp [arrive,w])]
              simp [atom]
    | some u =>
      rw [List.filterMap_cons_some (show d.arrive a i=some (i,u) by simp [arrive,w]),enter_cons]
      simp [atom,unit]

theorem out_flux (s : List Nat) :
    total (fun x => atom (opposite v) (d.pin x (!a x))) s=
      (degree v (s.filterMap (d.depart a)):Int) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [total,ih]
    cases w : d.pin i (!a i) with
    | none => rw [List.filterMap_cons_none (show d.depart a i=none by simp [depart,w])]
              simp [atom]
    | some u =>
      rw [List.filterMap_cons_some (show d.depart a i=some ⟨i,opposite u,d.pin i (a i)⟩ by simp [depart,w])]
      by_cases e : u=opposite v
      · simp [atom,degree,row,e,Int.add_comm]
      · have z : opposite u≠v := by intro k;apply e;rw [←k,flip_flip]
        simp [atom,degree,row,e,z]

theorem neutral (t : balanced (d.q a) (d.l a)) :
    total (fun x => imbalance v (d.pin x) (a x)) d.ids=0 := by
  have k (s : List Nat) :
      total (fun x => imbalance v (d.pin x) (a x)) s=
      total (fun x => atom v (d.pin x (a x))) s-
      total (fun x => atom (opposite v) (d.pin x (!a x))) s := by
    induction s with
    | nil => rfl
    | cons i s ih => simp only [total,imbalance] at *;omega
  have w : enter v (d.ins a)=enter v (d.ids.filterMap (d.arrive a)) :=
    total_perm _ (d.in_perm a)
  rw [k,d.in_flux,d.out_flux,←w]
  change enter v (inputs _ _)-↑(degree v (d.l a))=0
  rw [t];omega

theorem no_net (t : balanced (d.q a) (d.l a)) (r : Bool) :
    total (fun x => net r (d.pin x) (a x)) d.ids=0 := by
  have z (v w : Node) (s : List Nat) :
      total (fun x => imbalance v (d.pin x) (a x)+imbalance w (d.pin x) (a x)) s=
      total (fun x => imbalance v (d.pin x) (a x)) s+
      total (fun x => imbalance w (d.pin x) (a x)) s := by
    induction s with
    | nil => rfl
    | cons i s ih => simp only [total] at *;omega
  cases r <;> simp only [net,↓reduceIte,Bool.false_eq_true] <;> rw [z,d.neutral _ _ t,d.neutral _ _ t];all_goals rfl

end Board
end Bicolor.Phase.Incidence
