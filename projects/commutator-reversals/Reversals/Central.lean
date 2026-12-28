import Reversals.Base.Branch

/-! # Diagrams whose first row and first column have length below half

The two parities are treated together. This auxiliary interpolation of the
central Catalan numbers permits induction by a single box at a time.
-/

namespace Reversals.Trace
open ShapesData ShapesData.Shapes Young
set_option maxHeartbeats 1500000

def centre (m : ℕ) : ℤ := D (2*m+1 : ℕ) m

theorem centre_fac {m : ℕ} (hm : 1 ≤ m) :
    centre m * fac m * fac (m+2) = 2 * fac (2*m+1) := by
  have he := eval_D (n:=2*m+1) hm (by omega)
  rw [first,show 2*m+1-m=m+1 by omega] at he
  have he' := hook_D (m+1) m (by omega)
  rw [show ((m+1:ℕ):ℤ)-m+1=2 by omega] at he'
  unfold centre
  rw [mul_assoc,← he',← he]
  ring

theorem centre_step {m : ℕ} (hm : 1 ≤ m) : centre (m+1) ≤ 4*centre m := by
  have a := centre_fac hm
  have b := centre_fac (by omega : 1 ≤ m+1)
  rw [show 2*(m+1)+1=2*m+1+1+1 by omega, fs (2*m+1+1),fs (2*m+1),
    show m+1+2=m+2+1 by omega,fs (m+2),fs m] at b
  push_cast at b
  have e : centre (m+1) * ((m:ℤ)+3) = (4*(m:ℤ)+6)*centre m := by
    apply mul_right_cancel₀ (show ((m:ℤ)+1)*fac m*fac (m+2) ≠ 0 from
      (mul_pos (mul_pos (by omega) (fac_pos _)) (fac_pos _)).ne')
    linear_combination b - (4*(m:ℤ)+6)*((m:ℤ)+1)*a
  have p : 0 < centre m := dim_D_pos hm (by omega)
  apply le_of_mul_le_mul_right _ (by omega : (0:ℤ) < m+3)
  rw [e]
  nlinarith

def floorBound (n : ℕ) : ℤ :=
  if n % 2 = 1 then centre (n/2) else 2*centre ((n-1)/2)

theorem odd_floor (m : ℕ) : floorBound (2*m+1) = centre m := by
  rw [floorBound,if_pos (by omega),show (2*m+1)/2=m by omega]

theorem even_floor (m : ℕ) : floorBound (2*m+2) = 2*centre m := by
  rw [floorBound,if_neg (by omega),show (2*m+2-1)/2=m by omega]

theorem double {n : ℕ} (hn : 3 ≤ n) : floorBound (n+1) ≤ 2 * floorBound n := by
  by_cases h : n % 2 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2,by omega⟩
    rw [odd_floor,show 2*m+1+1=2*m+2 by omega,even_floor]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+2 := ⟨(n-2)/2,by omega⟩
    rw [even_floor,show 2*m+2+1=2*(m+1)+1 by omega,odd_floor]
    have := centre_step (by omega : 1 ≤ m)
    omega

theorem iterate {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    floorBound (n+r) ≤ 2^r * floorBound n := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ 2 * floorBound (n+r) := double (by omega)
      _ ≤ 2 * (2^r * floorBound n) := by omega
      _ = _ := by rw [pow_succ]; ring

private theorem extend_rect {r : ℕ} (hr : 3 ≤ r)
    (base : floorBound (3*r) ≤ degree (List.replicate 3 r))
    {k : ℕ} (hk : 3 ≤ k) : floorBound (k*r) ≤ degree (List.replicate k r) := by
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ k hk ih =>
    rw [Nat.succ_mul]
    have hh : 3 ≤ k*r := by nlinarith
    exact (iterate hh r).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (rect_grow hk hr))

theorem rectangle {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    floorBound (k*r) ≤ degree (List.replicate k r) := by
  apply extend_rect hr _ hk
  rw [Nat.mul_comm,rect_symm (by decide) (by omega)]
  apply extend_rect (by decide) _ hr
  decide +kernel

variable {n a : ℕ} {l : Shape}

theorem area (h : Fits n a l) : n ≤ l.length * l.headD 0 := by
  have ha := recapped h (le_refl _)
  have e := cells_bound l (cells_total ha).2 (p:=1) (t:=l.headD 0) (by omega)
  rwa [(cells_total ha).1,(shape_height h).1] at e

private theorem at_two (h : Fits (n+1) a l)
    {i j : ℕ} (hi : corner l i) (hj : corner l j) (hij : i < j) : 2 ≤ degree l := by
  have := two_cuts h hi hj hij
  have := degree_pos (cut h hi)
  have := degree_pos (cut h hj)
  omega

private theorem small_rect {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    2 ≤ degree (List.replicate k r) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  have h := rect_fit (j+2) (by omega : 1 ≤ r)
  obtain ⟨s,he⟩ : ∃ s, (j+2)*r=s+1+1 := ⟨(j+2)*r-2,by have : 2 ≤ (j+2)*r := (by nlinarith); omega⟩
  rw [he] at h
  have hc := last_corner (by omega : 0 < r) (j+1)
  obtain ⟨u,v⟩ := rect_two hr j
  exact le_trans (at_two (cut h hc) u v (by omega)) (one_cut h hc)

theorem nontrivial (h : Fits n a l) (hr : l.headD 0 < n) (hk : l.length < n) :
    2 ≤ degree l := by
  cases n with
  | zero => omega
  | succ n =>
    rcases split_corners h with hrct|⟨i,j,hij,hi,hj⟩
    · have hs := area h
      have h2 : 2 ≤ l.length := by by_contra!; nlinarith
      have h3 : 2 ≤ l.headD 0 := by by_contra!; nlinarith
      exact hrct.symm ▸ small_rect h3 h2
    exact at_two h hi hj hij

theorem row_edge {m : ℕ} (hm : 1 ≤ m) (h : Fits (m+1) m l) (hl : l.length ≤ m) :
    centre m ≤ degree (m::l) := by
  have ge := nontrivial h (Nat.lt_succ_of_le (cap h)) (by omega)
  have hb := dim_row h hm 1
  rw [show m+(m+1)=2*m+1 by omega,show m+1+1=m+2 by omega,fs m,
    show fac 1 = 1 by decide] at hb
  push_cast at hb
  rw [show (2:ℤ)*(m+1)-(m+1)=m+1 by ring,mul_one] at hb
  apply le_of_mul_le_mul_right _ (mul_pos (fac_pos m) (fac_pos (m+2)))
  rw [← mul_assoc,centre_fac hm]
  apply le_of_mul_le_mul_left _ (by omega : (0:ℤ) < m+1)
  calc
    _ ≤ ((m:ℤ)+1)*degree l*fac (2*m+1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ge (by omega))
        (fac_pos _).le
    _ ≤ _ := hb.trans (by apply le_of_eq; ring)

private theorem edge (h : Fits n a l) (he : 2*l.headD 0+1 = n) (hl : 2*l.length < n) :
    floorBound n ≤ degree l := by
  cases h with
  | nil => simp at he
  | @cons r b c t hr _ ht =>
    simp only [List.headD_cons,List.length_cons] at he hl
    have : b = r+1 := by omega
    subst b
    rw [← he,odd_floor]
    exact row_edge hr ht (by omega)

theorem central (h : Fits n a l) (hr : 2*l.headD 0 < n) (hk : 2*l.length < n) :
    floorBound n ≤ degree l := by
  induction n generalizing a l with
  | zero => omega
  | succ n ih =>
    have hs := area h
    have h2 : 3 ≤ l.length := by by_contra!; nlinarith
    have h3 : 3 ≤ l.headD 0 := by by_contra!; nlinarith
    by_cases he : 2*l.headD 0+1 = n+1
    · exact edge h he hk
    by_cases ht : 2*l.length+1 = n+1
    · rw [← degree_trans h]
      exact edge (trans_fits h) (by rw [trans_head h]; exact ht)
        (by rw [trans_length]; exact hr)
    rcases split_corners h with hrct|⟨i,j,hij,hi,hj⟩
    · have hh := rectangle h3 h2
      rwa [← rect_dims h hrct,← hrct] at hh
    have step (p : ℕ) (hc : corner l p) : floorBound n ≤ degree (remove l p) :=
      ih (cut h hc) (by have := remove_cap h hc; omega)
        (by have := remove_length l p; omega)
    have := step i hi
    have := step j hj
    have := two_cuts h hi hj hij
    have := double (by omega : 3 ≤ n)
    omega

end Reversals.Trace
