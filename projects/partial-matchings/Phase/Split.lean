import Phase.Menu

/-! Split a residual inventory into at most two colour-components.
The empty component uses the open empty determinant (value one). -/
namespace Bicolor.Phase.Incidence
open Tile Routing
set_option maxHeartbeats 1800000

def group (b : Bool) : Tile → Bool
  | plain (.tail _ c _) | plain (.loop _ c _) | across c _ => c==b
  | _ => false

def parts (l : List Tile) : List Tile × List Tile :=
  if bridges l=0 then (l.filter (group true),l.filter (group false)) else (l,[])

def anchor (l : List Tile) : Option Nat :=
  if tips l true=0 ∧ tips l false=0 ∧
    (0<bridges l ∨ 0<loops l true ∨ 0<loops l false) then some 0 else none

theorem no_tail {l : List Tile} (r : tips l true=0) (b : tips l false=0) :
    ∀ k∈l,∀ u,∃v,locate k u=some v := by
  induction l with
  | nil => simp
  | cons k l ih =>
    have t := counts l true
    have z := counts l false
    change endsHere true k+tips l true=0 at r
    change endsHere false k+tips l false=0 at b
    have h : tips l true=0 ∧ tips l false=0 ∧ endsHere true k=0 ∧ endsHere false k=0 := by
      cases k with
      | plain x =>
        cases x with
        | tail _ c _ => cases c <;> simp [endsHere] at b r ⊢ <;> omega
        | _ => simp [endsHere] at b r ⊢;omega
      | _ => simp [endsHere] at b r ⊢;omega
    intro x m
    rcases List.mem_cons.mp m with e|q
    · subst x
      intro u
      cases k with
      | plain x =>
        cases x with
        | bar s _ => cases s <;> cases u <;> exact ⟨_,rfl⟩
        | loop s c _ => cases s <;> cases c <;> cases u <;> exact ⟨_,rfl⟩
        | tail s c _ => cases c <;> simp [endsHere] at h
      | across c _ | skew c _ => cases c <;> cases u <;> exact ⟨_,rfl⟩
    · exact ih h.1 h.2.1 _ q

theorem mode_ok (l : List Tile) : (board l).mode (anchor l) := by
  unfold anchor
  split
  next t =>
    have e : ∃ r,(board l).ids=0::r := by
      cases l with
      | nil => simp [bridges,loops,total] at t
      | cons k l => exact ⟨List.range' 1 l.length,rfl⟩
    obtain ⟨r,v⟩ := e
    apply fixed_ring _ v
    intro i m
    have u : tiles l i∈l := by
      have k := List.mem_map_of_mem (f:=tiles l) m
      rwa [recover] at k
    exact no_tail t.1 t.2.1 _ u
  next => trivial

theorem separated {l : List Tile} (e : bridges l=0) (c : Bool) :
    let u := l.filter (group c)
    bridges u=0 ∧ tips u c=tips l c ∧ tips u (!c)=0 ∧ loops u c=loops l c ∧
       loops u (!c)=0 ∧ delta u c=delta l c ∧ delta u (!c)=0 := by
  induction l with
  | nil => simp [bridges,loops,tips,delta,total]
  | cons k l ih =>
    have b := (counts l true).1
    have a := (entry k true).1
    change isBridge k+bridges l=0 at e
    specialize ih (by omega)
    have z : isBridge k=0 := by omega
    cases k with
    | plain x =>
      cases x with
      | bar s n => simp [isBridge,Many.bridge,fragment,endpoint,L,R,Raw.K.L,Raw.K.R] at z
      | loop s d n | tail s d n =>
        cases c <;> cases d <;>
          simp [List.filter_cons,group,bridges,tips,loops,delta,total,z,colorLoop,endsHere,
            excess,Many.tailDiff,fragment,endpoint,L,R,Raw.K.L,Raw.K.R] at ih ⊢ <;> omega
    | skew s n => simp [isBridge,Many.bridge,fragment,endpoint,L,R] at z
    | across d n =>
      cases c <;> cases d <;>
        simp [List.filter_cons,group,bridges,tips,loops,delta,total,z,colorLoop,endsHere,
          excess,Many.tailDiff,fragment,endpoint,L,R] at ih ⊢ <;> omega

theorem c_sum (l : List Tile) :
    Board.rings (anchor (parts l).1)+Board.rings (anchor (parts l).2)=(closedCount l).toNat := by
  by_cases e : bridges l=0
  · obtain ⟨r,t,u,v,w,_,_⟩ := separated e true
    obtain ⟨b,f,g,i,j,_,_⟩ := separated e false
    simp [parts,e,anchor,r,t,u,v,w,b,f,g,i,j,closedCount,circles,island] at *
    repeat' split
    all_goals simp [Board.rings] <;> omega
  · have k := (counts l true).1
    have p : 0<bridges l := by omega
    have x : anchor []=none := by decide
    simp only [parts,e,↓reduceIte,x,closedCount,circles]
    simp only [anchor,p,true_or,and_true]
    repeat' split
    all_goals simp [Board.rings] <;> omega

theorem q_sum {l : List Tile} (h : evenSides l) :
    (oddMin (parts l).1).toNat+(oddMin (parts l).2).toNat=(oddMin l).toNat := by
  by_cases e : bridges l=0
  · obtain ⟨r,_,_,_,_,u,v⟩ := separated e true
    obtain ⟨b,_,_,_,_,i,j⟩ := separated e false
    have p := (initBounds h).pa
    have t := (initBounds h).pb
    simp [parts,e,oddMin,Bicolor.q,q2,mag,r,u,v,b,i,j] at *
    omega
  · have x : oddMin []=0 := by decide
    simp [parts,e,x]

end Bicolor.Phase.Incidence
