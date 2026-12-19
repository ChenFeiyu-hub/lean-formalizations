import Phase.Coupons

/-! Counts read directly from the two ends. The mixed pieces contribute
to the bridge/loop quotas but never to the supply of short coupons. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (ov tiny fours)

open Many (End)
def endpoint : Tip → End Bool
  | pin s c => .pin c s
  | free t => .tip t
def fragment (k : Tile) : Many.Link Bool := (endpoint k.L,endpoint k.R)
def isBridge (k : Tile) := Many.bridge (fragment k)
def colorLoop (c : Bool) (k : Tile) : Int := match k with
  | plain (.loop _ d _) | across d _ => if c=d then 1 else 0
  | _ => 0
def endsHere (c : Bool) (k : Tile) : Int := match k with
  | plain (.tail _ d _) => if c=d then 1 else 0
  | _ => 0
def excess (c : Bool) (k : Tile) := Many.tailDiff c (fragment k)
def bridges (l : List Tile) := total isBridge l
def loops (l : List Tile) (c : Bool) := total (colorLoop c) l
def tips (l : List Tile) (c : Bool) := total (endsHere c) l
def delta (l : List Tile) (c : Bool) := total (excess c) l
def closedCount (l : List Tile) :=
  circles (bridges l) (tips l true) (tips l false) (loops l true) (loops l false)
def oddMin (l : List Tile) := q (delta l true) (-delta l false) (bridges l)

theorem total_map {α β : Type} (f : β → Int) (g : α → β) (l : List α) :
    total f (l.map g)=total (fun t => f (g t)) l := by
  induction l <;> simp [total, *]

theorem entry (k : Tile) (c : Bool) :
    0≤isBridge k ∧ 0≤colorLoop c k ∧ -endsHere c k≤excess c k ∧ excess c k≤endsHere c k ∧
    excess c k%2=endsHere c k%2 ∧
    sockets true c k+sockets false c k=isBridge k+2*colorLoop c k+endsHere c k ∧
    Many.ends (fragment k)≤1 ∧
    2*(k.len:Int)%4=2*colorLoop true k+2*colorLoop false k+
      endsHere true k+endsHere false k-excess true k+excess false k := by
  cases k with
  | plain k =>
    cases k with
    | bar s =>
      cases s <;> cases c <;> simp [len,Raw.K.len,fragment,endpoint,L,R,Raw.K.L,Raw.K.R,
        isBridge,Many.bridge,colorLoop,endsHere,excess,Many.tailDiff,sockets,site,Many.ends,Many.nTip] <;> omega
    | loop s d | tail s d =>
      cases s <;> cases d <;> cases c <;> simp [len,Raw.K.len,fragment,endpoint,L,R,Raw.K.L,Raw.K.R,
        isBridge,Many.bridge,colorLoop,endsHere,excess,Many.tailDiff,sockets,site,Many.ends,Many.nTip,Raw.shade]
      all_goals repeat' split
      all_goals omega
  | skew s | across s =>
    cases s <;> cases c <;> simp [len,fragment,endpoint,L,R,
      isBridge,Many.bridge,colorLoop,endsHere,excess,Many.tailDiff,sockets,site,Many.ends,Many.nTip] <;> omega

theorem counts (l : List Tile) (c : Bool) :
    0≤bridges l ∧ 0≤loops l c ∧ -tips l c≤delta l c ∧ delta l c≤tips l c ∧
    delta l c%2=tips l c%2 ∧
    quota l true c+quota l false c=bridges l+2*loops l c+tips l c ∧
    2*oddBefore l=2*loops l true+2*loops l false+tips l true+tips l false-delta l true+delta l false := by
  induction l with
  | nil => cases c <;> decide
  | cons k l ih =>
    have := entry k c
    simp only [quota,bridges,loops,tips,delta,oddBefore,total] at ih ⊢
    omega

theorem initBounds {l} (h : evenSides l) :
    Bounds (delta l true) (-delta l false) (bridges l) (tips l true) (tips l false) := by
  have u := counts l true
  have v := counts l false
  have f := h true
  have g := h false
  constructor <;> omega

theorem ledger {l} (h : evenSides l) :
    2*(unassigned l-oddBefore l)=2*bridges (clean l)+delta (clean l) true-delta (clean l) false := by
  have e (l : List Tile) :
      2*bridges l+delta l true-delta l false =
      2*bridges (clean l)+delta (clean l) true-delta (clean l) false := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      match k with
      | across c 0 | across c 1 | across c (n+2) | plain t | skew s n =>
        simp [bridges,delta,clean,keep,total,isBridge,excess,Many.bridge,Many.tailDiff,
          fragment,endpoint,L,R] at ih ⊢ <;> omega
  have u := counts l true
  have v := counts l false
  have f := h true
  have g := h false
  unfold unassigned
  rw [←e]
  omega

theorem physical_net {l} (h : evenSides l) :
    Many.Legal (l.map fragment) ∧ Many.active (l.map fragment) := by
  constructor
  · intro c b
    have balance (t : List Tile) :
        total (Many.count c b) (t.map fragment)=quota t b c-quota t (!b) c := by
      have single (x : Tip) :
          Many.side c b (endpoint x)=site x b c-site x (!b) c := by
        cases x with
        | free => simp [site,endpoint,Many.side]
        | pin s d => cases s <;> cases d <;> cases c <;> cases b <;> simp [site,endpoint,Many.side]
      induction t with
      | nil => rfl
      | cons k t ih =>
        simp only [quota] at *
        rw [List.map_cons,total,total,total,ih]
        simp only [Many.count,sockets,fragment,single]
        omega
    rw [balance]
    cases b <;> simp [h c]
  · intro e m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact (entry k true).2.2.2.2.2.2.1

theorem odd_optimum {l} (h : evenSides l) :
    Minimum (Many.Achieves (l.map fragment)) id (oddMin l) := by
  obtain ⟨v,w⟩ := physical_net h
  have e := Many.two_color v w
  rw [total_map,total_map,total_map] at e
  exact e
end Bicolor.Phase
