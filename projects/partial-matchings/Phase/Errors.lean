import Phase.Lines

/-! Relate the error of a direction at physical terminal addresses to
the two ends of each chain in any reference direction. -/
namespace Bicolor.Phase.Incidence.Board
open Directed
open Reading (Choice)
set_option maxHeartbeats 1500000
variable (d : Board) (a b : Choice)

def fault (i : Nat) : Nat :=
  (if (d.pin i (!b i)).isNone && !(d.red i (!b i)) then 1 else 0) +
  (if (d.pin i (b i)).isNone && d.red i (b i) then 1 else 0)

def errors := (d.ids.map (d.fault b)).sum
def leftCost (i : Nat) := if turn a b i=d.red i (!a i) then 1 else 0
def rightCost (i : Nat) := if turn a b i=d.red i (a i) then 0 else 1

private theorem lone (i : Nat) :
    d.fault b i=
      (if (d.pin i (!a i)).isNone then d.leftCost a b i else 0)+
      (if (d.pin i (a i)).isNone then d.rightCost a b i else 0) := by
  cases y : turn a b i with
  | false =>
    simp only [fault,leftCost,rightCost,y,still y]
    cases (d.red i (!a i)) <;> cases (d.red i (a i)) <;> simp
  | true =>
    simp only [fault,leftCost,rightCost,y,other y,Bool.not_not]
    cases (d.red i (!a i)) <;> cases (d.red i (a i)) <;> simp [Nat.add_comm]

theorem sides :
    d.errors b =
      (((d.q a).map Prod.fst).map (d.leftCost a b)).sum+
      ((ends (d.l a)).map (d.rightCost a b)).sum := by
  suffices t : ∀ s : List Nat, (∀ i∈s,i∈d.ids) →
      (s.map (d.fault b)).sum=
       (((s.filterMap (d.beginAt a)).map Prod.fst).map (d.leftCost a b)).sum+
       ((ends (s.filterMap (d.depart a))).map (d.rightCost a b)).sum from t _ (fun _ h => h)
  intro s
  induction s with
  | nil => intro; rfl
  | cons i s ih =>
    intro p
    have m := p i (.head _)
    have k := ih (fun j h => p j (.tail _ h))
    rw [List.map_cons,List.sum_cons,k,d.lone a b i]
    cases y : d.pin i (!a i) with
    | none =>
      obtain ⟨v,u⟩ := d.live _ m _ y
      simp only [Bool.not_not] at u
      rw [List.filterMap_cons_some (show d.beginAt a i=some (i,v) by simp [beginAt,y,u]),
          List.filterMap_cons_none (show d.depart a i=none by simp [depart,y])]
      simp [u,Nat.add_assoc]
    | some v =>
      let e : Edge := ⟨i,opposite v,d.pin i (a i)⟩
      rw [List.filterMap_cons_none (show d.beginAt a i=none by simp [beginAt,y]),
          List.filterMap_cons_some (show d.depart a i=some e by simp [depart,y,e])]
      unfold ends
      cases r : d.pin i (a i) with
      | none =>
        rw [List.filterMap_cons_some (show stopName e=some i by simp [stopName,e,r])]
        simp;omega
      | some w =>
        rw [List.filterMap_cons_none (show stopName e=none by simp [stopName,e,r])]
        simp

theorem empty_ends {l : Edges} (t : sealed l) : ends l=[] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨v,h⟩ := t _ (.head _)
    unfold ends
    rw [List.filterMap_cons_none (show stopName e=none by simp [stopName,h])]
    exact ih (fun x m => t x (.tail _ m))

theorem no_fault (h : d.q a=[]) (p : sealed (d.l a)) : d.errors b=0 := by
  rw [d.sides a b,h,empty_ends p];rfl

end Bicolor.Phase.Incidence.Board
