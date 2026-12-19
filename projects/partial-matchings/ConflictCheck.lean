import Std

/- Arithmetic for the two budget problems. The graph decomposition, scan,
   storage bounds, and graph reductions remain paper proofs. -/
namespace ConflictCheck

theorem priceSigns (x y z : Int) (y2 : y ≤ 2*x) (lo : 2*x+5*y ≤ 4*z)
    (hi : z ≤ 3*y-2*x) :
    let κ := 2*x-y
    let ν := 2*y-3*x
    let ρ := 3*y-2*x-z
    let ω := 2*max 0 (x+y-z)
    let δ := z-y
    0 ≤ ω ∧ 2*ω ≤ κ ∧ 0 ≤ ρ ∧ ρ+κ ≤ δ ∧ 2*κ+2*ν-ρ=δ := by
  dsimp; omega

theorem bridgeMinimum (p q u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let k := min p q
    let j := min u (q-k) + min v (p-k)
    2*k+j = min (p+q) (min (2*p+u) (2*q+v)) := by
  dsimp; omega

theorem emptyBridges (p q u v r : Int) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 0 ≤ r) :
    let k := min p q
    let j := min u (q-k) + min v (p-k)
    p+q+u+v+r-2*(k+j)=0 ↔ r=0 ∧ (u=0 ∨ v=0) ∧ p+u=q+v := by
  dsimp; omega

-- In terms of D and the two counts of same-side two-edge bridges.
def bridgeMass (D u v : Int) : Int :=
  let z := D-u+v
  max z (-z) + 3*(u+v) - 4*(min v (max z 0) + min u (max (-z) 0))

theorem originalMass (p q u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let k := min p q
    let j := min u (q-k) + min v (p-k)
    p+q+3*(u+v)-2*k-4*j = bridgeMass (p+u-q-v) u v := by
  dsimp [bridgeMass]; omega

theorem bridgeBound (D u v : Int) (_hu : 0 ≤ u) (hv : 0 ≤ v) :
    max D (-D) ≤ bridgeMass D u v ∧
    3*min u v ≤ bridgeMass D u v := by
  unfold bridgeMass
  dsimp; omega

set_option maxHeartbeats 900000 in
theorem bridgeCap (D u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min 7 (bridgeMass D u v) = min 7 (bridgeMass D (min u 9) (min v 9)) := by
  have h := bridgeBound D u v hu hv
  have h' := bridgeBound D (min u 9) (min v 9) (by omega) (by omega)
  by_cases large : max D (-D) ≥ 7 ∨ min u v ≥ 3
  · omega
  by_cases small : u ≤ 9 ∧ v ≤ 9
  · have hm : min u 9 = u := by omega
    have hn : min v 9 = v := by omega
    rw [hm, hn]
  unfold bridgeMass
  dsimp; omega

def fee (k w n : Int) := if n ≤ 0 then 0 else if n ≤ 6 then k-w else k

theorem corrections (k w r b e : Int) (hw : 0 ≤ w) (hk : 2*w ≤ k)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (he : 0 ≤ e) :
    let u := fee k w r
    let v := fee k w b
    let t := fee k w (r+b+e)
    0 ≤ u ∧ 0 ≤ v ∧ u ≤ k ∧ v ≤ k ∧ u ≤ t ∧ v ≤ t ∧
    (e=0 → t ≤ u+v) := by
  dsimp [fee]
  repeat' first | omega | split

-- R and B mean that the respective colour has no terminal. J means m>0.
-- a, b, M already incorporate the nonnegative factor k.
theorem residual (R B J : Bool) (a b M k u v t : Int)
    (_hk : 0 ≤ k) (hm : 0 ≤ M) (hr : R=true → a=0) (hb : B=true → b=0)
    (h0 : J=false → M=0) (h2 : J=true → R=true ∨ B=true → 2*k ≤ M)
    (hu : 0 ≤ u ∧ u ≤ k) (hv : 0 ≤ v ∧ v ≤ k)
    (ht : u ≤ t ∧ v ≤ t) (hs : J=false → t ≤ u+v) :
    let s := (if R then u else 0)+(if B then v else 0)
    let w := if R && B then t else 0
    let x := max 0 (a+b)
    let y := M+max a b
    max x y + 2*(if J then w else s) = max (x+2*s) (y+2*w) := by
  cases R <;> cases B <;> cases J <;> simp_all <;> omega

-- At least l pins were used on closed cycles and at least half of
-- the other N-l positions were used in paths.
theorem mixedBudget (N l b c : Nat) (hS : N+l ≤ 2*b) (hC : 2*c+l ≤ N) :
    l+c ≤ b ∧ (l+c=b → N+l=2*b ∧ 2*c+l=N) := by omega

end ConflictCheck
