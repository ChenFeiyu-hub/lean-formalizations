import Phase.Factorials

/-! A direct four-state open-trail count. The certificate is a finite
list of transition tables, one table per legal map restricted to actual
input names. This does not require any connectivity hypothesis. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node
open Routing
variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v w : Node}

theorem flat_length (f : Edge → List Code) (s : Edges) :
    ((s.flatMap f).length:Int)=total (fun e => (f e).length) s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.flatMap_cons,List.length_append,Int.natCast_add,ih,total]

theorem same_total (x y : Edge → Int) (s : Edges) (p : ∀ a∈s,x a=y a) :
    total x s=total y s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [total,total,p _ (.head _),ih (fun a m => p a (.tail _ m))]

theorem directed_count {n : Nat} (b : balanced q l) (fuel : l.length=n) :
    ((schedules n q l).length:Int)=weight l := by
  induction n generalizing q l with
  | zero =>
    have z := List.eq_nil_of_length_eq_zero fuel
    subst l
    cases q with
    | nil => rw [weight_nil];rfl
    | cons u q =>
      have t := b.busy
      simp [degree,row] at t
  | succ n ih =>
    cases q with
    | nil =>
      have ne : l≠[] := by intro t;rw [t] at fuel;simp at fuel
      rw [weight,rootless b ne,Int.zero_mul]
      cases l with
      | nil => contradiction
      | cons => rfl
    | cons u q =>
      rw [schedules,flat_length,←weight_step b]
      apply same_total
      intro a p
      obtain ⟨h,t⟩ := row_iff.mp p
      rw [List.length_map]
      exact ih (b.step h t) (by rw [List.length_erase_of_mem h,fuel];omega)

def enumerates (z : List Code) (p : Map → Prop) (i : Jobs) (d : Int) :=
  (z.length:Int)=d ∧ z.Nodup ∧
  (∀ f,p f ↔ ∃ c∈z,records f c) ∧
  (∀ c∈z,∃ f,records f c) ∧
  (∀ f,∀ c∈z,∀ t∈z,records f c → records f t → c=t) ∧
  (∀ c∈z,∀ f g,records f c → (records g c ↔ ∀ a∈i,f a.1=g a.1))

theorem open_count (h : fresh q l) (b : balanced q l) :
    enumerates (schedules l.length q l) (legal q l) (inputs q l) (det (lap l)*mass l) :=
  ⟨directed_count b rfl,no_duplicates h _,legal_iff h rfl,
   fun _ m => produces h m,fun _ _ m _ t => canonical h m t,
   fun _ m _ _ r => same_restricted m r⟩

end Bicolor.Phase.Directed
