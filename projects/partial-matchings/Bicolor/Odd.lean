import Bicolor.Stitch
namespace Bicolor.Routing
set_option maxHeartbeats 1000000

def tone (u v c : Bool) := if c then u else v
def color (o : Option Pin) (t : Pin) : Bool :=
  match o with
  | some p => p.1
  | none => t.1
def tip (u v : Bool) (o : Option Pin) (t : Pin) : Int :=
  if o.isNone then (if t.2 = tone u v t.1 then 1 else -1) else 0
def toll (u v x y : Bool) : Int := if tone u v x = tone u v y then 0 else 2

/-- Four dual inequalities. Each free terminal earns ±1. A change of
    potential between the two incident colors costs 2. -/
def score (u v : Bool) (z : Arc) : Int :=
  tip u v z.src z.first + tip u v z.dst z.last -
  toll u v (color z.src z.first) (color z.dst z.last)

def odd (z : Arc) : Int :=
  if z.src.isNone && z.dst.isNone && (z.first.2 == z.last.2) then 1 else 0
def wrong (z : Arc) : Int :=
  (if z.src.isNone && !z.first.2 then 1 else 0) +
  (if z.dst.isNone && z.last.2 then 1 else 0)

theorem toll_triangle (u v x y z : Bool) :
    toll u v x z ≤ toll u v x y + toll u v y z := by
  unfold toll
  repeat' split
  all_goals first | omega | simp_all

variable {x y : Arc} {p : Pin}
theorem score_join (u v : Bool) (h : x.dst = some p) (k : y.src = some p) :
    score u v x + score u v y ≤ score u v (x.join y) := by
  have := toll_triangle u v (color x.src x.first) p.1 (color y.dst y.last)
  simp only [score,Arc.join,h,k]
  change tip u v x.src x.first + 0 - toll u v (color x.src x.first) p.1 +
    (0 + tip u v y.dst y.last - toll u v p.1 (color y.dst y.last)) ≤ _
  omega

theorem const_join (h : x.dst = some p) (k : y.src = some p) :
    score true true x + score true true y = score true true (x.join y) := by
  simp [score,Arc.join,h,k,tip,toll,tone]

theorem wrong_join (h : x.dst = some p) (k : y.src = some p) :
    wrong x + wrong y = wrong (x.join y) := by
  simp [wrong,Arc.join,h,k]

variable {xs ys : List Arc}

theorem Thread.dual (r : Thread xs ys) (u v : Bool) :
    total (score u v) xs ≤ total (score u v) ys := by
  induction r with
  | stop => exact Int.le_refl _
  | join _ pe h k _ _ ih =>
    have := score_join u v h k
    rw [total_perm _ pe,total,total]
    rw [total] at ih
    omega

theorem Thread.invariant (r : Thread xs ys) (f : Arc → Int)
    (step : ∀ {x y : Arc} {p : Pin}, x.dst = some p → y.src = some p →
      f x + f y = f (x.join y)) :
    total f xs = total f ys := by
  induction r with
  | stop => rfl
  | join _ pe h k _ _ ih =>
    rw [total_perm _ pe,total,total,←Int.add_assoc,step h k]
    exact ih

theorem closed_arc (z : Arc) (e : z.src = z.dst) (u v : Bool) :
    score u v z ≤ 2*odd z ∧ odd z ≤ wrong z ∧
    (2*odd z - score true true z) % 4 = 0 := by
  rw [show score u v z = tip u v z.dst z.first + tip u v z.dst z.last -
      toll u v (color z.dst z.first) (color z.dst z.last) by simp only [score,e]]
  cases h : z.dst with
  | some p => simp [score,odd,wrong,e,h,tip,color,toll]
  | none =>
    cases a : z.first.2 <;> cases b : z.last.2 <;>
      simp [score,odd,wrong,e,h,a,b,tip,color,toll,tone] <;>
      repeat' split
    all_goals first | omega | simp_all | grind

theorem Done.dual (d : Done ys) (u v : Bool) :
    total (score u v) ys ≤ 2*total odd ys ∧ total odd ys ≤ total wrong ys ∧
      (2*total odd ys - total (score true true) ys) % 4 = 0 := by
  induction ys with
  | nil => simp [total]
  | cons z ys ih =>
    specialize ih (fun y hy => d _ (.tail _ hy))
    have := closed_arc z (d _ (.head _)) u v
    simp only [total]
    omega

theorem Thread.odd_le (r : Thread xs ys) : total odd ys ≤ total wrong xs := by
  rw [r.invariant wrong wrong_join]
  exact (r.done.dual true true).2.1

/-- Input scores can be read directly on the *unoriented* pieces. -/
def Scores (xs : List Arc) (a b m : Int) : Prop :=
  total (score true true) xs = a-b ∧ total (score false false) xs = b-a ∧
  total (score true false) xs = a+b-2*m ∧ total (score false true) xs = -a-b-2*m

theorem Thread.odd_lower (r : Thread xs ys) {a b m : Int} (input : Scores xs a b m)
    (hm : 0 ≤ m) (pa : a%2 = m%2) (pb : b%2 = m%2) :
    q a b m ≤ total odd ys ∧ (total odd ys - q a b m) % 2 = 0 := by
  have lb (u v : Bool) := Int.le_trans (r.dual u v) (r.done.dual u v).1
  have h1 := lb true true
  have h2 := lb false false
  have h3 := lb true false
  have h4 := lb false true
  have e := (r.done.dual true true).2.2
  rw [←r.invariant _ const_join] at e
  rcases input with ⟨s1,s2,s3,s4⟩
  have h := q_even pa pb
  unfold q2 mag at h
  omega

end Bicolor.Routing
