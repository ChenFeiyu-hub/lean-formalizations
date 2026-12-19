import Std

/-!
# Two complete observations near the price ratio 2 : 3 : 5

This is the finite perturbation part of Section 8. An input is a finite list
of labelled alternatives with four integer statistics. The hypotheses
`LayerShape` and the local cost formula `cost` are interfaces to the graph
arguments in the paper. The conclusion preserves membership for every label,
including distinct labels with identical statistics.

The proof produces a direction with small integer coordinates and a
sufficient scale. In particular a different price ray can be chosen
arbitrarily close to the original one by increasing the scale.
-/
namespace TwoInputs

structure Entry where
  label : Nat
  D : Int  -- cost at P
  H : Int  -- adjacency changes, E - 2K
  B : Int  -- number of four-cycles
  V : Int  -- number of six-cycles

abbrev Row := List Entry

def Best (r : Row) (f : Entry → Int) (i : Entry) : Prop :=
  i ∈ r ∧ ∀ j ∈ r, f i ≤ f j

/-- The fixed-completion formula in a neighbourhood of P. -/
def cost (x y z : Int) (i : Entry) : Int :=
  (2*x-y)*i.D + (2*y-3*x)*i.H + (2*x+z-3*y)*i.B - 2*max (x+y-z) 0*i.V

theorem base (i : Entry) : cost 2 3 5 i = i.D := by
  simp [cost, show (2:Int)*2-3 = 1 by decide, show (2:Int)*3-3*2 = 0 by decide,
    show (2:Int)*2+5-3*3 = 0 by decide, show max ((2:Int)+3-5) 0 = 0 by decide]

/-- Directions (a,b) give prices (2n, 3n+a, 5n+b). -/
def slope (a b : Int) (i : Entry) :=
  -a*i.D + (2*a)*i.H + (b-3*a)*i.B - 2*max (a-b) 0*i.V

theorem expansion (a b n : Int) (i : Entry) :
    cost (2*n) (3*n+a) (5*n+b) i = n*i.D + slope a b i := by
  unfold cost slope
  rw [show 2*(2*n)-(3*n+a) = n + -a by omega, Int.add_mul,
      show 2*(3*n+a)-3*(2*n) = 2*a by omega,
      show 2*(2*n)+(5*n+b)-3*(3*n+a) = b-3*a by omega,
      show 2*n+(3*n+a)-(5*n+b) = a-b by omega]
  omega

/-- On regular layers H is constant. Variation in V has slope 0, 1
or 2 with respect to B. A singleton also satisfies this condition. -/
def Regular (r : Row) (v : Int) :=
  ∀ i j, Best r Entry.D i → Best r Entry.D j →
    i.H = j.H ∧ i.V-j.V = v*(i.B-j.B)

/-- Switching to the exceptional layer increases H and B by two
and removes a six-cycle. Either order of the observations is allowed. -/
def Exceptional (r : Row) :=
  ∀ i j, Best r Entry.D i → Best r Entry.D j →
    ∃ e : Int, i.H-j.H = 2*e ∧ i.B-j.B = 2*e ∧ i.V-j.V = -e

def LayerShape (r : Row) :=
  Exceptional r ∨ Regular r 0 ∨ Regular r 1 ∨ Regular r 2

def Flat (r : Row) (a b : Int) :=
  ∀ i j, Best r Entry.D i → Best r Entry.D j → slope a b i = slope a b j

private theorem tied {r : Row} {i j : Entry} (hi : Best r Entry.D i)
    (hj : Best r Entry.D j) : i.D = j.D :=
  Int.le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)

/-- With two regular rows, the same direction works independently of v. -/
private theorem regularPlus {r : Row} {v : Int} (hr : Regular r v) : Flat r 1 3 := by
  intro i j hi hj
  have hd := tied hi hj
  have hh := (hr i j hi hj).1
  simp only [slope, hd, hh, show (3:Int)-3*1 = 0 by decide,
    show max ((1:Int)-3) 0 = 0 by decide, Int.zero_mul, Int.mul_zero]

private theorem exceptionalPair {r s : Row} (hr : Exceptional r) (hs : LayerShape s) :
    ∃ a b : Int, -5 ≤ a ∧ a ≤ -1 ∧ b = a-2 ∧ Flat r a b ∧ Flat s a b := by
  -- With v = 0, 1 or 2 take a = -(2v+1), b = a-2.
  -- Then h = 2 and u = 4v. Both slopes agree on the ties.
  rcases hs with hs | hs | hs | hs
  · refine ⟨-1,-3,by decide,by decide,by decide,?_,?_⟩
    all_goals
      intro i j hi hj
      have hd := tied hi hj
      simp only [slope, show max ((-1:Int)- -3) 0 = 2 by decide]
    · obtain ⟨e,_,_,_⟩ := hr i j hi hj
      omega
    · obtain ⟨e,_,_,_⟩ := hs i j hi hj
      omega
  · refine ⟨-1,-3,by decide,by decide,by decide,?_,?_⟩
    all_goals
      intro i j hi hj
      have hd := tied hi hj
      simp only [slope, show max ((-1:Int)- -3) 0 = 2 by decide]
    · obtain ⟨e,_,_,_⟩ := hr i j hi hj
      omega
    · obtain ⟨_,_⟩ := hs i j hi hj
      omega
  · refine ⟨-3,-5,by decide,by decide,by decide,?_,?_⟩
    all_goals
      intro i j hi hj
      have hd := tied hi hj
      simp only [slope, show max ((-3:Int)- -5) 0 = 2 by decide]
    · obtain ⟨e,_,_,_⟩ := hr i j hi hj
      omega
    · obtain ⟨_,_⟩ := hs i j hi hj
      omega
  · refine ⟨-5,-7,by decide,by decide,by decide,?_,?_⟩
    all_goals
      intro i j hi hj
      have hd := tied hi hj
      simp only [slope, show max ((-5:Int)- -7) 0 = 2 by decide]
    · obtain ⟨e,_,_,_⟩ := hr i j hi hj
      omega
    · obtain ⟨_,_⟩ := hs i j hi hj
      omega

theorem commonDirection {r s : Row} (hr : LayerShape r) (hs : LayerShape s) :
    ∃ a b : Int, ((a=1 ∧ b=3) ∨ (-5 ≤ a ∧ a ≤ -1 ∧ b=a-2)) ∧
      Flat r a b ∧ Flat s a b := by
  by_cases er : Exceptional r
  · obtain ⟨a,b,lo,hi,e,f,g⟩ := exceptionalPair er hs
    exact ⟨a,b,.inr ⟨lo,hi,e⟩,f,g⟩
  by_cases es : Exceptional s
  · obtain ⟨a,b,lo,hi,e,f,g⟩ := exceptionalPair es hr
    exact ⟨a,b,.inr ⟨lo,hi,e⟩,g,f⟩
  refine ⟨1,3,.inl ⟨rfl,rfl⟩,?_,?_⟩
  · rcases hr.resolve_left er with h|h|h <;> exact regularPlus h
  · rcases hs.resolve_left es with h|h|h <;> exact regularPlus h

private theorem bounded (r : Row) (f : Entry → Int) :
    ∃ m : Int, ∀ i ∈ r, -m ≤ f i ∧ f i ≤ m := by
  induction r with
  | nil => exact ⟨0, by simp⟩
  | cons j js ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨max m (max (f j) (-f j)), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · omega
    · have := h i mem
      omega

private theorem stable {r : Row} {a b n m : Int} (hr : Flat r a b) (hn : 2*m < n)
    (bd : ∀ i ∈ r, -m ≤ slope a b i ∧ slope a b i ≤ m) (i : Entry) :
    Best r (cost 2 3 5) i ↔ Best r (cost (2*n) (3*n+a) (5*n+b)) i := by
  rw [show cost 2 3 5 = Entry.D from funext base]
  have strict (u v : Entry) (hu : u ∈ r) (hv : v ∈ r) (d : u.D < v.D) :
      cost (2*n) (3*n+a) (5*n+b) u < cost (2*n) (3*n+a) (5*n+b) v := by
    have h₁ := bd u hu
    have h₂ := bd v hv
    have h := Int.mul_le_mul_of_nonneg_left (show u.D+1 ≤ v.D by omega)
      (show 0 ≤ n by omega)
    rw [Int.mul_add, Int.mul_one] at h
    rw [expansion, expansion]
    omega
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro j hj
    have le := h.2 j hj
    rcases (show i.D < j.D ∨ i.D = j.D by omega) with lt|eq
    · exact Int.le_of_lt (strict i j h.1 hj lt)
    · have hj' : Best r Entry.D j := ⟨hj, fun k hk => eq ▸ h.2 k hk⟩
      rw [expansion, expansion, eq, hr i j h hj']
      exact Int.le_refl _
  · intro h
    refine ⟨h.1, ?_⟩
    intro j hj
    have le := h.2 j hj
    have bad := strict j i hj h.1
    by_cases hlt : j.D < i.D
    · have := bad hlt
      omega
    · omega

/-- Beyond a common threshold every scale gives a positive, nonproportional
price triple in the region where four-cycles use a double swap and longer
cycles (length ≥ 8) can be opened. Both complete optimum sets are preserved. -/
theorem twoInsufficient {r s : Row} (hr : LayerShape r) (hs : LayerShape s) :
    ∃ a b N : Int, ∀ n ≥ N,
      let x := 2*n
      let y := 3*n+a
      let z := 5*n+b
      0 < x ∧ x < y ∧ y < 2*x ∧ y < z ∧ z < 2*x+y ∧ 2*x < 3*(z-y) ∧
      2*y ≠ 3*x ∧
      (∀ i, Best r (cost 2 3 5) i ↔ Best r (cost x y z) i) ∧
      (∀ i, Best s (cost 2 3 5) i ↔ Best s (cost x y z) i) := by
  obtain ⟨a,b,dir,fr,fs⟩ := commonDirection hr hs
  obtain ⟨m,hm⟩ := bounded (r++s) (slope a b)
  refine ⟨a,b,max 10 (2*m+1),?_⟩
  intro n hn
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · exact stable fr (show 2*m < n by omega) (fun i hi => hm i (List.mem_append.mpr (.inl hi)))
  · exact stable fs (show 2*m < n by omega) (fun i hi => hm i (List.mem_append.mpr (.inr hi)))

end TwoInputs
