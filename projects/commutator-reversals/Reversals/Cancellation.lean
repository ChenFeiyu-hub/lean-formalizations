import Reversals.Factorial

/-! # A Vandermonde quotient involving only occupied starts

Every pair of unoccupied starts cancels. At a moved start the product
over the unoccupied starts becomes a quotient of two factorial products
with the occupied factors removed. This identity is also valid when two
moved endpoints coincide, with division by zero interpreted as zero.
-/

noncomputable section
namespace Reversals.Fast
open Finset Alt Young Beads ShapesData.Shapes
set_option maxHeartbeats 2000000
variable {n : ℕ}
abbrev Index (n : ℕ) := Fin (n+1)

def ratio (z : Vec (n+1)) (i j : Index n) : ℝ :=
  if i<j then ((j.val:ℝ)-i.val) / (z i + (j.val:ℝ) - (i.val+z j)) else 1
def facRatio (z : Vec (n+1)) (i : Index n) : ℝ :=
  ((n-i.val+z i).factorial:ℝ) / (n-i.val).factorial
def square (s t : Finset (Index n)) (f : Index n → Index n → ℝ) :=
  ∏ i ∈ s, ∏ j ∈ t, f i j

variable (z : Vec (n+1)) (s : Finset (Index n))

theorem gap (i j : Index n) :
    (base z i:ℝ) - base z j = z i + (j.val:ℝ) - (i.val+z j) := by
  have h (k : Index n) : k.rev.val = n-k.val := by rw [Fin.val_rev]; omega
  simp only [base,h,Nat.cast_add,Nat.cast_sub (show i.val ≤ n by omega),
    Nat.cast_sub (show j.val ≤ n by omega)]
  ring

theorem van_zero (n : ℕ) :
    vand (base (0 : Vec (n+1))) = facts (base (0 : Vec (n+1))) := by
  have e : padded [] (n+1) = 0 := funext fun i => entry_out (by simp)
  have h := hooks_vand (Fits.nil (cap:=0)) (d:=n+1) (by simp)
  simpa only [e,hooks,Nat.cast_one,one_mul] using h

theorem full_ratio :
    quotient (base z) = (∏ i,facRatio z i) * square univ univ (ratio z) := by
  have he : square univ univ (ratio z) = vand (base (0:Vec (n+1))) / vand (base z) := by
    unfold vand square
    simp only [← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    by_cases h : i < j
    · simp [ratio,h,gap]
    simp [ratio,h]
  have hf : (∏ i, facRatio z i) = facts (base z) / facts (base (0:Vec (n+1))) := by
    rw [facts,facts,← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hi : i.rev.val = n-i.val := by rw [Fin.val_rev]; omega
    simp only [facRatio,base,hi,Pi.zero_apply,zero_add,Nat.add_comm (z i)]
  rw [he,hf,van_zero,quotient,div_mul_div_cancel₀]
  exact ne_of_gt (prod_pos fun _ _ => by positivity)

theorem cross_ratio {i j : Index n} (hne : i ≠ j) (hz : z j = 0) :
    ratio z i j * ratio z j i = ((j.val:ℝ)-i.val) / (j.val + (z i:ℝ) - i.val) := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [ratio,ratio,if_pos hl,if_neg (not_lt.mpr hl.le),hz]
    simp [add_comm]
  rw [ratio,ratio,if_neg (not_lt.mpr hl.le),if_pos hl,hz]
  rw [one_mul,Nat.cast_zero,zero_add,← neg_div_neg_eq]
  congr 1 <;> ring

def Supported : Prop := ∀ i ∉ s, z i = 0
def Clear : Prop := ∀ i ∈ s, ∀ j ∉ s, j.val + z i ≠ i.val

theorem outside_collision (hs : Supported z s) (h : ¬ Clear z s) :
    quotient (base z) = 0 := by
  unfold Clear at h
  push_neg at h
  obtain ⟨i,hi,j,hj,he⟩ := h
  apply collision
  intro inj
  have hh : base z i = base z j := by
    simp only [base,Fin.val_rev,hs j hj]; omega
  exact hj (inj hh ▸ hi)

theorem separate (hs : Supported z s) : quotient (base z) =
    (∏ i ∈ s, facRatio z i * ∏ j ∈ sᶜ, ((j.val:ℝ)-i.val) / (j.val+(z i:ℝ)-i.val)) *
       square s s (ratio z) := by
  have f : (∏ i ∈ sᶜ, facRatio z i) = 1 := by
    apply prod_eq_one
    intro i hi
    rw [facRatio,hs i (mem_compl.mp hi),Nat.add_zero,div_self (by positivity)]
  have p (t : Finset (Index n)) :
      square t univ (ratio z) = square t s (ratio z) * square t sᶜ (ratio z) := by
    unfold square
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (prod_mul_prod_compl s (ratio z i)).symm
  have e : square sᶜ sᶜ (ratio z) = 1 := by
    apply prod_eq_one
    intro i hi
    apply prod_eq_one
    intro j hj
    unfold ratio
    split
    next he =>
      rw [hs i (mem_compl.mp hi),hs j (mem_compl.mp hj)]
      simp only [Nat.cast_zero,zero_add,add_zero]
      exact div_self (sub_ne_zero.mpr (by exact_mod_cast (show j.val ≠ i.val from (show i.val < j.val from he).ne')))
    rfl
  have u : square s sᶜ (ratio z) * square sᶜ s (ratio z) =
      ∏ i ∈ s, ∏ j ∈ sᶜ, ((j.val:ℝ)-i.val) / (j.val+(z i:ℝ)-i.val) := by
    unfold square
    rw [prod_comm (s:=sᶜ),← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    exact cross_ratio z (by intro he; exact mem_compl.mp hj (he ▸ hi)) (hs j (mem_compl.mp hj))
  have w : square univ univ (ratio z) = square s univ (ratio z) *
      square sᶜ univ (ratio z) := (prod_mul_prod_compl s _).symm
  rw [full_ratio,w,p,p,e,← prod_mul_prod_compl s (facRatio z),f,
    prod_mul_distrib,← u]
  ring

def part (s : Finset (Index n)) (x a : ℕ) := ∏ j ∈ s, (nz (j.val+a) x : ℝ)

theorem part_ne (x a : ℕ) : part s x a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => nz_pos _ _

theorem part_compl (x a : ℕ) : part sᶜ x a = line n x a / part s x a := by
  rw [eq_div_iff (part_ne _ _ _),mul_comm]
  exact prod_mul_prod_compl s _

theorem row (hc : Clear z s) {i : Index n} (hi : i ∈ s) :
    facRatio z i * (∏ j ∈ sᶜ, ((j.val:ℝ)-i.val) / (j.val+(z i:ℝ)-i.val)) =
      single i.val (z i) * part s i.val (z i) / part s i.val 0 := by
  have e : (∏ j ∈ sᶜ, ((j.val:ℝ)-i.val) / (j.val+(z i:ℝ)-i.val)) =
      part sᶜ i.val 0 / part sᶜ i.val (z i) := by
    unfold part
    rw [← prod_div_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_compl.mp hj
    have hn : j.val ≠ i.val := fun h => hj' (Fin.ext h ▸ hi)
    rw [Nat.add_zero j.val,nz_eq hn,nz_eq (hc i hi j hj'),Nat.cast_add]
  rw [e,part_compl,part_compl,← single_eq (show i.val ≤ n from Nat.le_of_lt_succ i.isLt)]
  unfold facRatio
  have h1 := part_ne s i.val (z i)
  have h2 := part_ne s i.val 0
  have h3 := line_ne n i.val (z i)
  field_simp
  ring

theorem pair_up (f : Index n → Index n → ℝ) (hd : ∀ i, f i i = 1) :
    square s s f = square s s (fun i j => if i<j then f i j * f j i else 1) := by
  let g (i j : Index n) := if i<j then f i j else 1
  let h (i j : Index n) := if i<j then f j i else 1
  have h1 : square s s f = square s s g * square s s h := by
    unfold square
    rw [prod_comm (f:=h),← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with l|e|r
    · simp [g,h,l,not_lt.mpr l.le]
    · subst j; simp [g,h,hd]
    simp [g,h,r,not_lt.mpr r.le]
  rw [h1]
  unfold square
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases e : i<j <;> simp [g,h,e]

def denPair (z : Vec (n+1)) (i j : Index n) : ℝ :=
  if i<j then ((i.val:ℝ)-j.val) * (z i + (j.val:ℝ) - (i.val+z j)) else 1

theorem internal :
    square s s (ratio z) / ∏ i ∈ s, part s i.val 0 =
      1 / square s s (denPair z) := by
  let f (i j : Index n) := ratio z i j / (nz j.val i.val:ℝ)
  have he : square s s (ratio z) / ∏ i ∈ s, part s i.val 0 = square s s f := by
    simp only [f,part,square,Nat.add_zero,prod_div_distrib]
  have hd (i : Index n) : f i i = 1 := by simp [f,ratio,nz]
  rw [he,pair_up s f hd,one_div]
  simp only [square,← prod_inv_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases hij : i<j
  · have h : i.val < j.val := hij
    dsimp only [f]
    rw [if_pos hij,denPair,if_pos hij,ratio,ratio,if_pos hij,if_neg (not_lt.mpr hij.le),
      nz_eq h.ne,nz_eq h.ne']
    have hp : (j.val:ℝ)-i.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
    rw [div_right_comm,div_self hp,one_div,one_div,mul_comm,← mul_inv]
  rw [if_neg hij,denPair,if_neg hij,inv_one]

theorem compressed (hs : Supported z s) (hc : Clear z s) :
    quotient (base z) = (∏ i ∈ s, (single i.val (z i):ℝ) * part s i.val (z i)) /
        square s s (denPair z) := by
  rw [separate z s hs]
  have e : (∏ i ∈ s,facRatio z i * ∏ j ∈ sᶜ, ((j.val:ℝ)-i.val) /
      (j.val+(z i:ℝ)-i.val)) =
      ∏ i ∈ s, (single i.val (z i):ℝ)*part s i.val (z i) / part s i.val 0 :=
    prod_congr rfl fun _ hi => row z s hc hi
  rw [e,prod_div_distrib,div_mul_eq_mul_div,mul_div_assoc,internal,← mul_div_assoc,mul_one]

theorem integral (h : ∑ i, z i = n) : ∃ a : ℤ, (a:ℝ) = quotient (base z) := by
  by_cases hi : Function.Injective (base z)
  · obtain ⟨x,σ,hx⟩ := sort_beads z h hi
    rw [quotient_value hx]
    exact ⟨(hookProduct x:ℤ) * (Equiv.Perm.sign σ:ℤ),by simp [eps]⟩
  exact ⟨0,by rw [collision hi,Int.cast_zero]⟩

end Reversals.Fast
end
