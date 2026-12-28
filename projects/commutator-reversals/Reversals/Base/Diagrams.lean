import Reversals.Base.Counts

/-! # Row lengths, hook products and the transpose operation -/

set_option autoImplicit false



namespace ShapesData
set_option maxHeartbeats 4000000

def pascal : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => pascal n j + pascal n (j+1)

theorem stepP (n j : Nat) :
    ((j:Int)+1) * pascal n (j+1) = ((n:Int)-j) * pascal n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [pascal]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp [pascal] at h
      simp [pascal,h,Int.add_comm]
    | succ j =>
      simp only [pascal]
      have h := ih (j+1)
      simp only [Int.natCast_add,Int.natCast_one] at h ⊢
      calc
        _ = ((j:Int)+1) * pascal n (j+1) + ((j:Int)+1+1)*pascal n (j+1+1) + pascal n (j+1) := by ring
        _ = _ := by rw [ih j,h]; ring

def bin (n k : Int) : Int := pascal n.toNat k.toNat

theorem bin_step {n k : Int} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    (k+1)*bin n (k+1) = (n-k)*bin n k := by
  have h := stepP n.toNat k.toNat
  have h' : (k+1).toNat = k.toNat + 1 := by omega
  simp only [Int.toNat_of_nonneg hn,Int.toNat_of_nonneg hk] at h
  simpa only [bin,h'] using h

def D (n k : Int) : Int := bin n k - bin n (k-1)

end ShapesData

namespace ShapesData
set_option maxHeartbeats 3000000

theorem bin_back {n k : Int} (hn : 0 ≤ n) (hk : 1 ≤ k) :
    (n+1-k)*bin n (k-1) = k*bin n k := by
  have e := bin_step (n:=n) (k:=k-1) hn (by omega)
  rw [show k-1+1=k by omega,show n-(k-1)=n+1-k by omega] at e
  exact e.symm

end ShapesData

namespace ShapesData.Shapes

abbrev Shape := List Nat
inductive Fits : Nat → Nat → Shape → Prop
  | nil {cap} : Fits 0 cap []
  | cons {r n cap l} (hr : 1 ≤ r) (hc : r ≤ cap) (t : Fits n r l) : Fits (r+n) cap (r::l)

def height (l : Shape) (j : Nat) := (l.filter (fun r => decide (j ≤ r))).length
def trans (l : Shape) := (List.range' 1 (l.headD 0)).map (height l)
def hooks : Shape → Nat
  | [] => 1
  | r::l => (List.range' 1 r).foldl (fun z j => z * (r+1-j+height l j)) (hooks l)

def first (n i : Nat) : Shape := [n-i,i]

theorem first_valid {n i : Nat} (hi : 1 ≤ i) (h : 2*i ≤ n) :
    Fits n (n-i) (first n i) := by
  have u : Fits (i+0) (n-i) [i] := Fits.cons hi (by omega) Fits.nil
  have w : Fits (n-i+(i+0)) (n-i) [n-i,i] := Fits.cons (by omega) (by omega) u
  rwa [show n-i+(i+0)=n by omega] at w

end ShapesData.Shapes

namespace ShapesData.Shapes

set_option maxHeartbeats 4000000

def fac : Nat → Int
  | 0 => 1
  | m+1 => ((m:Int)+1)*fac m

theorem fs (n : Nat) : fac (n+1) = ((n:Int)+1)*fac n := rfl

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Int.mul_pos (by omega) ih

theorem choose_fact (n k : Nat) (h : k ≤ n) :
    pascal n k * fac k * fac (n-k) = fac n := by
  induction k with
  | zero => simp [pascal,fac]
  | succ k ih =>
    have q : fac (n-k) = ((n:Int)-k)*fac (n-(k+1)) := by
      conv => lhs; arg 1; rw [show n-k=n-(k+1)+1 by omega]
      rw [fac,show ((n-(k+1):Nat):Int)+1=(n:Int)-k by omega]
    rw [fs k]
    calc
      _ = (((k:Int)+1)*pascal n (k+1))*fac k * fac (n-(k+1)) := by ring
      _ = pascal n k * fac k * fac (n-k) := by rw [q,stepP]; ring
      _ = fac n := ih (by omega)

def sweep (l : Shape) (a p t z : Nat) : Nat :=
  (List.range' p t).foldl (fun e j => e * (a+1-j+height l j)) z

theorem sweep_step (l : Shape) (a p t z : Nat) : sweep l a p (t+1) z =
    sweep l a (p+1) t (z*(a+1-p+height l p)) := by
  simp [sweep,List.range']

theorem flat (l : Shape) (a p t z : Nat) (h : a+1=p+t)
    (g : ∀ j, p ≤ j → height l j = 0) :
    (sweep l a p t z : Int) = z*fac t := by
  induction t generalizing p z with
  | zero => simp [sweep,fac]
  | succ t ih =>
    rw [sweep_step, g p (by omega),show a+1-p+0=t+1 by omega]
    rw [ih (p+1) _ (by omega) (fun j r => g j (by omega))]
    simp only [fac, Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.mul_assoc]

theorem strip (l : Shape) (a p t z k : Nat)
    (h : a+1=p+t) (q : k ≤ a) (w : p ≤ k+1)
    (g : ∀ j, p ≤ j → height l j = if j ≤ k then 1 else 0) :
    (sweep l a p t z : Int)*((a:Int)-k+1) = z*fac (t+1) := by
  induction t generalizing p z with
  | zero =>
    have : a = k := by omega
    simp [this,sweep,fac]
  | succ t ih =>
    by_cases c : p ≤ k
    · rw [sweep_step,g p (by omega),if_pos c,show a+1-p+1=t+1+1 by omega]
      rw [ih (p+1) _ (by omega) (by omega) (fun j r => g j (by omega))]
      rw [fs (t+1),Int.natCast_mul, show ((t+1+1:Nat):Int)=((t+1:Nat):Int)+1 by omega,Int.mul_assoc]
    · rw [flat l a p (t+1) z h (fun j r => by rw [g j r,if_neg (by omega)])]
      rw [fs (t+1),show (a:Int)-k+1=((t+1:Nat):Int)+1 by omega]; ring

theorem single (k : Nat) : (hooks [k] : Int) = fac k := by
  have w := flat [] k 1 k 1 (by omega) (by intros; simp [height])
  simpa [sweep,hooks] using w

theorem hook_D (a k : Nat) (h : k ≤ a) :
    (hooks [a,k] : Int)*((a:Int)-k+1) = fac k * fac (a+1) := by
  have m := strip [k] a 1 a (hooks [k]) k (by omega) h (by omega) (by
    intro j _;by_cases e : j ≤ k <;> simp [height,e])
  rw [single] at m
  exact m

end ShapesData.Shapes

namespace ShapesData.Shapes
set_option maxHeartbeats 4000000

theorem D_mul {n k : Int} (hk : 1 ≤ k) (hn : k ≤ n) :
    D n k * (n-k+1) = bin n k * (n-2*k+1) := by
  unfold D
  calc
    _ = (n+1-k)*bin n k-(n+1-k)*bin n (k-1) := by ring
    _ = _ := by rw [bin_back (by omega) hk]; ring

theorem eval_D {n k : Nat} (h : 1 ≤ k) (hn : 2*k ≤ n) :
    D n k * (hooks (first n k) : Int) = fac n := by
  have t := hook_D (n-k) k (by omega)
  rw [show ((n-k:Nat):Int)=(n:Int)-k by omega,fs,
    show ((n-k:Nat):Int)=(n:Int)-k by omega,show (n:Int)-k-k+1=n-2*(k:Int)+1 by omega] at t
  have z : bin n k * fac k * fac (n-k) = fac n := by
    simpa [bin] using choose_fact n k (by omega)
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (by omega : 0 < (n:Int)-2*k+1))
  calc
    _ = D n k * ((hooks [n-k,k]:Int)*((n:Int)-2*k+1)) := by rw [Int.mul_assoc]; rfl
    _ = (D n k * ((n:Int)-k+1))*fac k * fac (n-k) := by rw [t]; ring
    _ = bin n k * fac k * fac (n-k) * ((n:Int)-2*k+1) := by rw [D_mul (by omega) (by omega)]; ring
    _ = _ := by rw [z]

theorem same {x y : Int} {n a b : Nat}
    (hx : x*(a:Int)=fac n) (hy : y*(b:Int)=fac n) : a=b ↔ x=y := by
  have p := fac_pos n
  constructor
  · intro g; subst b
    have nz : (a:Int) ≠ 0 := by intro h;rw [h,Int.mul_zero] at hx;omega
    exact Int.eq_of_mul_eq_mul_right nz (hx.trans hy.symm)
  · intro g; subst y
    have nz : x ≠ 0 := by intro h;rw [h,Int.zero_mul] at hx;omega
    have e := Int.eq_of_mul_eq_mul_left nz (hx.trans hy.symm)
    omega

end ShapesData.Shapes

namespace ShapesData.Shapes
set_option maxHeartbeats 4500000

def leftCells (l : Shape) (p : Nat) : Nat :=
  (l.map (fun r => r+1-p)).sum

theorem cells_step (l : Shape) {p : Nat} (_hp : 1 ≤ p) :
    leftCells l p = height l p + leftCells l (p+1) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    by_cases h : p ≤ r
    · simp [leftCells,height,h] at ih ⊢; omega
    · simp [leftCells,height,h] at ih ⊢; omega

theorem cells_bound {a p t : Nat} (l : Shape) (cap : ∀ r ∈ l, r ≤ a)
    (ht : a+1=p+t) : leftCells l p ≤ height l p * t := by
  induction l with
  | nil => simp [leftCells,height]
  | cons r l ih =>
    have g := cap r List.mem_cons_self
    specialize ih (fun k hk => cap k (List.mem_cons_of_mem r hk))
    by_cases h : p ≤ r
    · simp [leftCells,height,h,Nat.add_mul] at ih ⊢; omega
    · simp [leftCells,height,h] at ih ⊢; omega

theorem cells_total {b a : Nat} {l : Shape} (h : Fits b a l) :
    leftCells l 1 = b ∧ ∀ r ∈ l, r ≤ a := by
  induction h with
  | nil => simp [leftCells]
  | @cons r n cap l _ h _ ih =>
    constructor
    · simp [leftCells] at ih ⊢;exact ih.1
    · intro k hk
      cases List.mem_cons.mp hk with
      | inl e => omega
      | inr e => have := ih.2 k e;omega

end ShapesData.Shapes

namespace ShapesData.Shapes
set_option maxHeartbeats 5000000

theorem shape_height {a b : Nat} {l : Shape} (h : Fits b a l) :
    height l 1 = l.length ∧ l.length ≤ b := by
  induction h with
  | nil => simp [height]
  | @cons r n cap l hr _ t ih =>
    constructor
    · simp [height,hr] at ih ⊢; exact ih.1
    · rw [List.length_cons];omega

end ShapesData.Shapes

namespace Reversals.Young
open ShapesData.Shapes
variable {n a : ℕ} {l : Shape}

theorem of_sorted (hs : List.Sorted (· ≥ ·) l)
    (hp : ∀ r ∈ l, 1 ≤ r) (hc : ∀ r ∈ l, r ≤ a) : Fits l.sum a l := by
  induction l generalizing a with
  | nil => exact Fits.nil
  | cons r l ih =>
    rw [List.sum_cons]
    obtain ⟨h,t⟩ := List.sorted_cons.mp hs
    exact Fits.cons (hp _ List.mem_cons_self) (hc _ List.mem_cons_self)
      (ih t (fun _ e => hp _ (List.mem_cons_of_mem _ e)) h)

theorem total_rows (h : Fits n a l) : l.sum = n := by
  induction h <;> simp_all

theorem sorted_rows (h : Fits n a l) : List.Sorted (· ≥ ·) l := by
  induction h with
  | nil => simp
  | cons _ _ t ih => exact List.sorted_cons.mpr ⟨(cells_total t).2,ih⟩

theorem pos_rows (h : Fits n a l) : ∀ r ∈ l, 0 < r := by
  induction h with
  | nil => simp
  | cons hr _ _ ih => simpa only [List.forall_mem_cons] using And.intro hr ih

theorem cap (h : Fits n a l) : l.headD 0 ≤ a := by
  cases h with
  | nil => simp
  | cons _ hc _ => exact hc

theorem recapped (h : Fits n a l) {b : ℕ} (hb : l.headD 0 ≤ b) : Fits n b l := by
  cases h with
  | nil => exact Fits.nil
  | cons hr _ h => exact Fits.cons hr hb h

def rows (x : CycleType n) : Shape := Multiset.sort (· ≥ ·) x.parts

@[simp] theorem parts_rows (x : CycleType n) : (rows x : Multiset ℕ) = x.parts :=
  Multiset.sort_eq _ _

theorem rows_inj : Function.Injective (rows (n:=n)) := by
  intro x y h
  apply Nat.Partition.ext
  rw [← parts_rows x,← parts_rows y,h]

theorem valid (x : CycleType n) : Fits n n (rows x) := by
  have ht : (rows x).sum = n := by
    rw [← Multiset.sum_coe,parts_rows,x.parts_sum]
  have hs : List.Sorted (· ≥ ·) (rows x) := Multiset.sort_sorted _ _
  have hp : ∀ r ∈ rows x, 1 ≤ r := fun _ hr => x.parts_pos ((Multiset.mem_sort _).mp hr)
  have hf := of_sorted hs hp (a:=(rows x).sum) (by
    intro r hr
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) r hr)
  rwa [ht] at hf

def partition (h : Fits n a l) : CycleType n :=
  ⟨l,fun {r} hr => pos_rows h r hr,by rw [Multiset.sum_coe,total_rows h]⟩

@[simp] theorem rows_partition (h : Fits n a l) : rows (partition h) = l := by
  unfold rows partition
  exact List.eq_of_perm_of_sorted (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
    (Multiset.sort_sorted _ _) (sorted_rows h)

@[simp] theorem partition_rows (x : CycleType n) : partition (valid x) = x :=
  Nat.Partition.ext (parts_rows x)

end Reversals.Young

namespace Reversals.Young
open ShapesData ShapesData.Shapes

@[simp] theorem fac_eq (n : ℕ) : fac n = (n.factorial : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fs,ih,Nat.factorial_succ]; push_cast; rfl

end Reversals.Young
