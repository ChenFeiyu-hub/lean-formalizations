import Reversals.PhaseLaw

/-! # Two readings of a count modulo four

A count congruent to one contributes to both events. The code below
uses ordinary (unconditional) masses, including multiplicities.
-/

noncomputable section
namespace Reversals.ModFour
open Complex Boundary
set_option maxHeartbeats 1800000

def select (f : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :=
  if p k then f k else 0

def E (k : ℕ) := k%4 = 0 ∨ k%4 = 1
def F (k : ℕ) := k%4 = 1 ∨ k%4 = 2
instance (k : ℕ) : Decidable (E k) := by unfold E; infer_instance
instance (k : ℕ) : Decidable (F k) := by unfold F; infer_instance

def read (f : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] := ∑' k, select f p k
def encode (a b : ℝ) : ℂ := a-b+(a+b-1)*I

theorem term (f : ℕ → ℝ) (k : ℕ) :
    (f k : ℂ) * I^k = select f E k - (select f F k : ℂ) +
        ((select f E k : ℂ) + select f F k - f k) * I := by
  rw [I_pow_eq_pow_mod]
  rcases show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega with h|h|h|h <;>
    norm_num [select,E,F,h,show I^3 = -I by rw [pow_succ,I_sq]; ring]

theorem reads {f : ℕ → ℝ} (hf : HasSum f 1) (hp : ∀ k, 0 ≤ f k)
    (p : ℕ → Prop) [DecidablePred p] :
    HasSum (fun k => (select f p k : ℂ)) (read f p : ℂ) := by
  have hs := Summable.of_nonneg_of_le (g:=select f p)
    (fun k => by unfold select; split; exacts [hp _,le_rfl])
    (fun k => by unfold select; split; exacts [le_rfl,hp _]) hf.summable
  exact ofRealCLM.hasSum hs.hasSum

theorem unitroot {f : ℕ → ℝ} (hf : HasSum f 1) (hp : ∀ k, 0 ≤ f k) :
    HasSum (fun k => (f k : ℂ)*I^k) (encode (read f E) (read f F)) := by
  have ha := reads hf hp E
  have hb := reads hf hp F
  have hs : HasSum (fun k => (f k : ℂ)) 1 := by
    rw [← ofReal_one]
    exact ofRealCLM.hasSum hf
  exact ((ha.sub hb).add (((ha.add hb).sub hs).mul_right I)).congr_fun (term f)

theorem encode_inj {a b c d : ℝ} (he : encode a b = encode c d) : a=c ∧ b=d := by
  simp [encode,Complex.ext_iff] at he
  constructor <;> linarith

theorem poisson_root (a : ℝ) :
    HasSum (fun k => (Poisson.mass a k : ℂ) * I^k) (Complex.exp (a*(I-1))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ℂ ((a:ℂ)*I)
  rw [← Complex.exp_eq_exp_ℂ] at h
  rw [show (a:ℂ)*(I-1) = -a + a*I by ring,Complex.exp_add]
  apply (h.mul_left (Complex.exp (-a))).congr_fun
  intro k
  simp only [Poisson.mass,Poisson.term,ofReal_mul,ofReal_div,ofReal_pow,ofReal_exp,
    ofReal_neg,ofReal_natCast,mul_pow]
  ring

/-- The three shifts at a common open dyadic bin. -/
def shifts (z : ℕ) := (cluster 4 z,cluster 6 z,cluster 8 z)

theorem configurations (z : ℕ) :
    shifts z = (0,0,0) ∨ ∃ r : ℕ, shifts z = (2*r+1,2*r,2*r) ∨
      shifts z = (2*r+2,2*r+1,2*r) ∨ shifts z = (2*r+2,2*r+2,2*r+1) := by
  by_cases h : z < 4
  · left; simp [shifts,cluster_eq,h,show z < 6 by omega,show z < 8 by omega]
  right
  refine ⟨(z-4)/6,?_⟩
  simp only [shifts,cluster_eq,Prod.mk.injEq]
  split_ifs <;> omega

theorem realize (r : ℕ) :
    shifts (6*r+4) = (2*r+1,2*r,2*r) ∧
    shifts (6*r+6) = (2*r+2,2*r+1,2*r) ∧
    shifts (6*r+8) = (2*r+2,2*r+2,2*r+1) := by
  simp only [shifts,cluster_eq,Prod.mk.injEq]
  split_ifs <;> omega

def sumRoots (z : ℕ) : ℂ := I^(cluster 4 z) + I^(cluster 6 z) + I^(cluster 8 z)

def centres : Fin 7 → ℤ × ℤ
  | 0 => (3,0)
  | 1 => (2,1)
  | 2 => (0,1)
  | 3 => (-2,1)
  | 4 => (-2,-1)
  | 5 => (0,-1)
  | 6 => (2,-1)

def embed (p : ℤ × ℤ) : ℂ := (p.1:ℂ) + p.2*I
def leading (a : ℝ) (j : Fin 7) := embed (centres j)/3 * Complex.exp (a*(I-1))

theorem separate : ∀ i j : Fin 7, centres i = centres j → i = j := by decide +kernel
theorem avoid : ∀ i : Fin 7, centres i ≠ (0,0) := by decide +kernel

theorem embed_inj : Function.Injective embed := by
  intro p q he
  simpa [embed,Complex.ext_iff,Prod.ext_iff] using he

theorem leading_inj (a : ℝ) : Function.Injective (leading a) := by
  intro i j h
  have he := mul_right_cancel₀ (Complex.exp_ne_zero _) h
  apply separate i j
  exact embed_inj ((div_left_inj' (by norm_num : (3:ℂ) ≠ 0)).mp he)

theorem leading_ne (a : ℝ) (j : Fin 7) : leading a j ≠ 0 := by
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  apply div_ne_zero _ (by norm_num)
  exact fun h => avoid j (embed_inj (by rw [h]; simp [embed]))

def evalRoots (p : ℕ × ℕ × ℕ) : ℂ := I^p.1 + I^p.2.1 + I^p.2.2

private theorem odd_powers (r : ℕ) :
    (I^(2*r) = 1 ∧ I^(2*r+1) = I ∧ I^(2*r+2) = -1) ∨
    (I^(2*r) = -1 ∧ I^(2*r+1) = -I ∧ I^(2*r+2) = 1) := by
  rw [pow_add,pow_add,I_sq,pow_one,I_pow_eq_pow_mod]
  rcases show 2*r%4=0 ∨ 2*r%4=2 by omega with h|h <;> norm_num [h]

theorem possible (z : ℕ) : ∃ j, sumRoots z = embed (centres j) := by
  change ∃ j, evalRoots (shifts z) = embed (centres j)
  rcases configurations z with he|⟨r,he|he|he⟩
  · refine ⟨0,?_⟩
    rw [he,show centres 0 = (3,0) by rfl]
    norm_num [evalRoots,embed]
  · rw [he]
    rcases odd_powers r with ⟨h,h',_⟩|⟨h,h',_⟩
    · refine ⟨1,?_⟩
      rw [show centres 1 = (2,1) by rfl]
      norm_num [evalRoots,embed,h,h']; ring
    · refine ⟨4,?_⟩
      rw [show centres 4 = (-2,-1) by rfl]
      norm_num [evalRoots,embed,h,h']; ring
  · rw [he]
    rcases odd_powers r with ⟨h,h',h''⟩|⟨h,h',h''⟩
    · refine ⟨2,?_⟩
      rw [show centres 2 = (0,1) by rfl]
      norm_num [evalRoots,embed,h,h',h'']
    · refine ⟨5,?_⟩
      rw [show centres 5 = (0,-1) by rfl]
      norm_num [evalRoots,embed,h,h',h'']
  · rw [he]
    rcases odd_powers r with ⟨_,h',h''⟩|⟨_,h',h''⟩
    · refine ⟨3,?_⟩
      rw [show centres 3 = (-2,1) by rfl]
      norm_num [evalRoots,embed,h',h'']
    · refine ⟨6,?_⟩
      rw [show centres 6 = (2,-1) by rfl]
      norm_num [evalRoots,embed,h',h'']

theorem all_seven (j : Fin 7) : ∃ z, sumRoots z = embed (centres j) := by
  change ∃ z, evalRoots (shifts z) = embed (centres j)
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨0,?_⟩
    rw [show shifts 0 = (0,0,0) by decide +kernel,show centres 0 = (3,0) by rfl]
    norm_num [evalRoots,embed]
  · refine ⟨4,?_⟩
    rw [show shifts 4 = (1,0,0) from (realize 0).1,show centres 1 = (2,1) by rfl]
    norm_num [evalRoots,embed]; ring
  · refine ⟨6,?_⟩
    rw [show shifts 6 = (2,1,0) from (realize 0).2.1,show centres 2 = (0,1) by rfl]
    norm_num [evalRoots,embed]
  · refine ⟨8,?_⟩
    rw [show shifts 8 = (2,2,1) from (realize 0).2.2,show centres 3 = (-2,1) by rfl]
    norm_num [evalRoots,embed]
  · refine ⟨10,?_⟩
    rw [show shifts 10 = (3,2,2) from (realize 1).1,show centres 4 = (-2,-1) by rfl]
    norm_num [evalRoots,embed,show I^3 = -I by rw [pow_succ,I_sq]; ring]; ring
  · refine ⟨12,?_⟩
    rw [show shifts 12 = (4,3,2) from (realize 1).2.1,show centres 5 = (0,-1) by rfl]
    norm_num [evalRoots,embed,I_pow_four,show I^3 = -I by rw [pow_succ,I_sq]; ring]
  · refine ⟨14,?_⟩
    rw [show shifts 14 = (4,4,3) from (realize 1).2.2,show centres 6 = (2,-1) by rfl]
    norm_num [evalRoots,embed,I_pow_four,show I^3 = -I by rw [pow_succ,I_sq]; ring]

/-- The leading compound experiment is a mixture of three shifted Poisson laws. -/
theorem mixture_root (z : ℕ) (a : ℝ) : ∃ j : Fin 7, HasSum (fun k =>
    (Poisson.mass a k : ℂ) *
      (I^(k+cluster 4 z) + I^(k+cluster 6 z) + I^(k+cluster 8 z))/3) (leading a j) := by
  obtain ⟨j,hj⟩ := possible z
  refine ⟨j,?_⟩
  rw [leading,← hj]
  apply ((poisson_root a).mul_left (sumRoots z/3)).congr_fun
  intro k
  simp only [sumRoots,pow_add]
  ring

end Reversals.ModFour
end
