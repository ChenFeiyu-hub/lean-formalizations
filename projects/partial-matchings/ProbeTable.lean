import TwoInputs

/-!
# The three partner queries of Table 1

Enumerate both bijections from the socket lists and traverse the union
as a multigraph. Parallel edges of opposite colours form a two-cycle.
Labels start at zero in the order of the Cartesian product below.
The finite computations use the fixed-pair formula of Section 2.
They do not derive that formula from edit scripts.
-/
namespace ProbeTable
open TwoInputs

abbrev Edge := Nat × Nat

structure Matching where
  fixed : List Edge
  left : List Nat
  right : List Nat

structure Input where
  red : Matching
  blue : Matching
  query : Edge

def first : Input :=
  ⟨⟨[(2,3)], [1,4], [6,7]⟩, ⟨[(1,2)], [3,5], [6,8]⟩, (1,6)⟩

def second : Input :=
  ⟨⟨[(1,2),(5,6)], [3,4], [7,8]⟩, ⟨[(2,3),(6,7)], [1,4], [5,8]⟩, (3,8)⟩

def third : Input :=
  ⟨⟨[(4,5),(8,9)], [1,2,7], [3,6,10]⟩,
   ⟨[(1,2),(3,4),(5,6),(7,8)], [9,11], [10,12]⟩, (1,10)⟩

private def insertions (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertions a bs).map (b :: ·)

private def perms : List Nat → List (List Nat)
  | [] => [[]]
  | a :: as => (perms as).flatMap (insertions a)

def Matching.fill (m : Matching) :=
  (perms m.right).map fun p => m.fixed ++ m.left.zip p

/-- Remove one incident edge and return the vertex at its other end. -/
private def step (v : Nat) : List Edge → Option (Nat × List Edge)
  | [] => none
  | (a,b) :: es =>
    if a == v then some (b, es)
    else if b == v then some (a, es)
    else (step v es).map fun (w, rest) => (w, (a,b) :: rest)

private def walk : Nat → Nat → List Edge → Nat × List Edge
  | 0, v, es => (v, es)
  | k+1, v, es =>
    match step v es with
    | none => (v, es)
    | some (w, rest) => walk k w rest

inductive Part where
  | C (length : Nat)
  | P (length : Nat)
  deriving DecidableEq
open Part

/-- Follow an unused edge. If the walk does not close, extend it
from the opposite end as well. Each recursive call consumes at
least one edge, so the initial edge count suffices as fuel. -/
private def splitParts : Nat → List Edge → List Part
  | 0, _ | _, [] => []
  | k+1, (a,b) :: es =>
    let (v, rest) := walk k b es
    if v == a then C (es.length + 1 - rest.length) :: splitParts k rest
    else
      let (_, rem) := walk k a rest
      P (es.length + 1 - rem.length) :: splitParts k rem

abbrev Profile := Bool × List Part

def profiles (r : Input) : List Profile :=
  r.red.fill.flatMap fun red => r.blue.fill.map fun blue =>
    let es := red ++ blue
    (red.contains r.query, splitParts es.length es)

theorem profiles_first : profiles first =
    [(true,[C 4,P 1,P 1]), (true,[P 5,P 1]),
     (false,[P 5,P 1]), (false,[P 4,P 2])] := by decide

theorem profiles_second : profiles second =
    [(false,[C 6,C 2]), (false,[C 8]), (true,[C 8]), (true,[C 4,C 4])] := by decide

theorem profiles_third : profiles third =
    [(false,[C 6,C 4,P 1]), (false,[C 6,P 5]),
     (false,[C 6,C 4,P 1]), (false,[C 6,P 5]),
     (false,[C 10,P 1]), (false,[P 11]), (false,[C 10,P 1]), (false,[P 11]),
     (true,[C 10,P 1]), (true,[P 11]), (true,[C 10,P 1]), (true,[P 11])] := by decide

private def direct (x y z : Nat) : Part → Nat
  | P n => y*(n/2) + x*(n%2)
  | C n => min ((n/2-1)*z) (2*x + (n/2-1)*y)

private def changed : Part → Nat
  | P n => n
  | C n => if n == 2 then 0 else n

def entry (parts : List Part) (label : Nat) : Entry :=
  ⟨label, (parts.map (direct 2 3 5)).sum, (parts.map changed).sum,
    parts.count (C 4), parts.count (C 6)⟩

/-- Check the independent component evaluation of both prices
against the four-statistic evaluation used in `TwoInputs`. -/
def agrees (r : Input) : Bool :=
  (profiles r).all fun (_, ps) =>
    cost 2 3 5 (entry ps 0) == ((ps.map (direct 2 3 5)).sum : Nat) &&
    cost 3 4 6 (entry ps 0) == ((ps.map (direct 3 4 6)).sum : Nat)

theorem score_agreement : agrees first ∧ agrees second ∧ agrees third := by
  unfold agrees
  rw [profiles_first, profiles_second, profiles_third]
  decide

abbrev Table := List (Bool × Entry)

def table (r : Input) : Table :=
  (profiles r).zipIdx.map fun ((hit, ps), n) => (hit, entry ps n)

def winners (t : Table) (f : Entry → Int) : Table :=
  t.filter fun (_, i) => t.all fun (_, j) => decide (f i ≤ f j)

theorem winners_iff (t : Table) (f : Entry → Int) (hit : Bool) (i : Entry) :
    (hit,i) ∈ winners t f ↔ (hit,i) ∈ t ∧ Best (t.map Prod.snd) f i := by
  simp only [winners, List.mem_filter, List.all_eq_true, decide_eq_true_eq, Best]
  constructor
  · rintro ⟨h, le⟩
    refine ⟨h, List.mem_map.mpr ⟨_,h,rfl⟩, ?_⟩
    intro j hj
    obtain ⟨⟨b,k⟩,hk,rfl⟩ := List.mem_map.mp hj
    exact le (b,k) hk
  · rintro ⟨h,_,le⟩
    exact ⟨h, fun p hp => le p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩

/-- All optimal labels, followed by those supporting the queried red bond. -/
def observe (r : Input) (f : Entry → Int) : List Nat × List Nat :=
  let ws := winners (table r) f
  (ws.map (·.2.label), (ws.filter Prod.fst).map (·.2.label))

theorem observations :
    observe first (cost 2 3 5) = ([0,3],[0]) ∧
    observe second (cost 2 3 5) = ([0,3],[3]) ∧
    observe third (cost 2 3 5) = ([0,2,5,7,9,11],[9,11]) := by
  unfold observe table
  rw [profiles_first, profiles_second, profiles_third]
  decide

theorem comparison :
    observe first (cost 3 4 6) = observe first (cost 2 3 5) ∧
    observe second (cost 3 4 6) = observe second (cost 2 3 5) ∧
    observe third (cost 3 4 6) = ([0,2],[]) := by
  rw [observations.1, observations.2.1]
  unfold observe table
  rw [profiles_first, profiles_second, profiles_third]
  decide

end ProbeTable
