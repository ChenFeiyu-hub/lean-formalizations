import Phase.Trace

/-! Directions of actual fragment occurrences. Each occurrence has its
own integer label, even for two ends of the same type. The bit stored on
a visit is its reference direction. Terminals use true for red. -/
namespace Bicolor.Phase.Reading
set_option maxHeartbeats 1800000

structure Visit where
  label : Nat
  ref : Bool
  deriving Repr, DecidableEq

inductive Kind where
  | line (first last : Bool)
  | ring
  deriving Repr, DecidableEq
open Kind
structure Walk where
  head : Visit
  rest : List Visit
  kind : Kind
  deriving Repr, DecidableEq

def Walk.visits (w : Walk) := w.head::w.rest
def Walk.last (w : Walk) := w.visits.getLast (by simp [visits])
def Walk.names (w : Walk) := w.visits.map Visit.label
def Walk.odd (w : Walk) : Nat :=
  match w.kind with | line a b => if a=b then 1 else 0 | ring => 0
def Walk.closed (w : Walk) : Nat :=
  match w.kind with | line .. => 0 | ring => 1

abbrev Choice := Nat → Bool
def turn (f : Choice) (v : Visit) := f v.label != v.ref
def localOK (f : Choice) (v t : Visit) := turn f v=turn f t

/-- Along a reference walk the right end of v and the left end of t
make a bond. Exactly one of the two is an arrival. -/
theorem transition (f : Choice) (v t : Visit) :
    localOK f v t ↔ (!turn f v)≠turn f t := by
  unfold localOK
  cases turn f v <;> cases turn f t <;> decide

def linksOK (f : Choice) (a : Visit) : List Visit → Prop
  | [] => True
  | b::r => localOK f a b ∧ linksOK f b r

theorem adjacent (f : Choice) (v : Visit) (r : List Visit) :
    linksOK f v r ↔ ∀ a ∈ v::r,turn f a=turn f v := by
  induction r generalizing v with
  | nil => simp [linksOK]
  | cons t r ih =>
    rw [linksOK,ih]
    constructor
    · rintro ⟨h,k⟩ a m
      rcases List.mem_cons.mp m with rfl|w
      · rfl
      · exact (k a w).trans (Eq.symm h)
    · intro h
      have u := h t (by simp)
      exact ⟨u.symm,fun a k => (h a (.tail _ k)).trans u.symm⟩

def Walk.compatible (w : Walk) (f : Choice) :=
  linksOK f w.head w.rest ∧ (w.kind=ring → localOK f w.last w.head)

theorem Walk.coherent (w : Walk) (f : Choice) :
    w.compatible f ↔ ∀ a ∈ w.visits,turn f a=turn f w.head := by
  unfold compatible
  rw [adjacent]
  exact ⟨And.left,fun h => ⟨h,fun _ => h _ (List.getLast_mem _)⟩⟩

/-- One mismatch for each red sink or blue source. The two checks are at
the two different ends, even when a circuit has just one visit. -/
def Walk.wrong (w : Walk) (f : Choice) : Nat :=
  match w.kind with
  | ring => 0
  | line a b => (if turn f w.head=a then 1 else 0)+(if turn f w.last=b then 0 else 1)

def Walk.free (w : Walk) : Bool :=
  match w.kind with | ring => true | line a b => a==b
def Walk.preferred (w : Walk) : Bool :=
  match w.kind with | ring => false | line a _ => !a

theorem Walk.costs (w : Walk) (f : Choice) (h : w.compatible f) :
    w.odd≤w.wrong f ∧
    (w.wrong f=w.odd ↔ w.free=true ∨ turn f w.head=w.preferred) := by
  have e := (w.coherent f).mp h w.last (List.getLast_mem _)
  cases k : w.kind with
  | ring => simp [wrong,k,free,odd]
  | line a b =>
    cases a <;> cases b <;> cases t : turn f w.head <;>
      simp [wrong,k,free,odd,preferred,e,t]

def flipBit (t : Bool) (v : Visit) := if t then !v.ref else v.ref
def Walk.read (w : Walk) (t : Bool) := w.visits.map (flipBit t)
def Walk.code (w : Walk) (f : Choice) := w.names.map f

theorem Walk.read_distinct (w : Walk) : w.read false≠w.read true := by
  simp [read,visits,flipBit]

theorem bit_iff (f : Choice) (v : Visit) (t : Bool) :
    f v.label=flipBit t v ↔ turn f v=t := by
  unfold turn flipBit
  cases f v.label <;> cases v.ref <;> cases t <;> decide

theorem Walk.code_iff (w : Walk) (f : Choice) (t : Bool) :
    w.code f=w.read t ↔ w.compatible f ∧ turn f w.head=t := by
  rw [code,names,List.map_map,read,List.map_inj_left,coherent]
  simp only [Function.comp_apply,bit_iff]
  constructor
  · intro h
    have u := h w.head (.head _)
    exact ⟨fun a m => (h a m).trans u.symm,u⟩
  · rintro ⟨h,k⟩ a m
    exact (h a m).trans k

theorem Walk.exponent (w : Walk) :
    w.odd+w.closed=if w.free then 1 else 0 := by
  cases e : w.kind with
  | ring => simp [odd,closed,free,e]
  | line a b => cases a <;> cases b <;> simp [odd,closed,free,e]

abbrev Word := List Bool
abbrev Code := List Word
def encode (ws : List Walk) (f : Choice) := ws.map (fun w => w.code f)
def names (ws : List Walk) := ws.flatMap Walk.names
def odds (ws : List Walk) := (ws.map Walk.odd).sum
def circles (ws : List Walk) := (ws.map Walk.closed).sum
def contrary (ws : List Walk) (f : Choice) := (ws.map (fun w => w.wrong f)).sum
def compatible (ws : List Walk) (f : Choice) := ∀ w∈ws, w.compatible f

def readings : List Walk → List Code
  | [] => [[]]
  | w::r =>
    let tail := readings r
    if w.free then (tail.map (w.read false :: ·)) ++ (tail.map (w.read true :: ·))
    else tail.map (w.read w.preferred :: ·)

theorem count (ws : List Walk) :
    (readings ws).length=2^(odds ws+circles ws) := by
  induction ws with
  | nil => rfl
  | cons w r ih =>
    have e : odds (w::r)+circles (w::r)=odds r+circles r+(if w.free then 1 else 0) := by
      rw [←w.exponent]
      simp [odds,circles];omega
    rw [e,readings]
    cases g : w.free <;> simp [g,ih,Nat.pow_succ,Nat.mul_two]

theorem distinct (ws : List Walk) : (readings ws).Nodup := by
  induction ws with
  | nil => simp [readings]
  | cons w r ih =>
    have m (t) : ((readings r).map (w.read t :: ·)).Nodup :=
      Raw.nd_map ih (by simp)
    rw [readings]
    split
    · apply List.pairwise_append.mpr
      refine ⟨m _,m _,?_⟩
      intro a u b v
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
      simp [w.read_distinct]
    · exact m _

theorem contrary_min (ws : List Walk) (f : Choice) (h : compatible ws f) :
    odds ws≤contrary ws f := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w r ih =>
    have a := (w.costs f (h w (.head _))).1
    specialize ih (fun v e => h v (.tail _ e))
    exact Nat.add_le_add a ih

theorem membership (ws : List Walk) (f : Choice) :
    encode ws f∈readings ws ↔ compatible ws f ∧ contrary ws f=odds ws := by
  induction ws with
  | nil => simp [encode,readings,compatible,contrary,odds]
  | cons w r ih =>
    have reps (b : Bool) :
        encode (w::r) f ∈ ((readings r).map (w.read b :: ·)) ↔
          (w.compatible f ∧ turn f w.head=b) ∧ (compatible r f ∧ contrary r f=odds r) := by
      rw [←ih,←Walk.code_iff]
      change w.code f::encode r f ∈ _ ↔ _
      constructor
      · intro h
        obtain ⟨a,e,v⟩ := List.mem_map.mp h
        obtain ⟨x,y⟩ := List.cons.inj v
        exact ⟨x.symm,y ▸ e⟩
      · rintro ⟨u,v⟩
        exact List.mem_map.mpr ⟨_,v,by rw [u]⟩
    have sel : encode (w::r) f∈readings (w::r) ↔
        w.compatible f ∧ (w.free=true ∨ turn f w.head=w.preferred) ∧
          compatible r f ∧ contrary r f=odds r := by
      rw [readings]
      split
      · rename_i g
        rw [List.mem_append,reps,reps]
        cases h : turn f w.head <;> simp [g,and_assoc]
      · rename_i g
        rw [reps];simp [g,and_assoc]
    rw [sel]
    have eq : compatible (w::r) f ↔ w.compatible f ∧ compatible r f := by
      simp [compatible]
    rw [eq]
    change _ ↔ _ ∧ w.wrong f+contrary r f=w.odd+odds r
    constructor
    · rintro ⟨u,v,k,z⟩
      exact ⟨⟨u,k⟩,by rw [(w.costs f u).2.mpr v,z]⟩
    · rintro ⟨⟨u,k⟩,z⟩
      have m := contrary_min r f k
      have n := (w.costs f u).1
      exact ⟨u,(w.costs f u).2.mp (by omega),k,by omega⟩

end Bicolor.Phase.Reading
