import Phase.Strand

/-! Disjoint complete components on a specified matching, with the same four readings as the original endpoint theorem. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

inductive Scheme (t : Nat → Tile) (p : Contact) : List Nat → Score → Prop where
  | nil : Scheme t p [] 0
  | line {l a b i j} : Strand p l a b → face t a=free i → face t b=free j →
      Scheme t p l (.rest (Raw.ov i j) 0)
  | ring {l a b} : Strand p l a b → edge p b a → Scheme t p l (.circle (mass (l.map t)))
  | add {l r u v} : Scheme t p l u → Scheme t p r v → Scheme t p (l++r) (u+v)
  | perm {l r : List Nat} {u} : l.Perm r → Scheme t p l u → Scheme t p r u

def rings (u : Score) := u.k+u.v+u.l
@[simp] theorem rings_zero : rings 0=0 := rfl
@[simp] theorem rings_add (u v : Score) : rings (u+v)=rings u+rings v := by simp [rings];omega
@[simp] theorem rings_rest (i j : Int) : rings (.rest i j)=j := by simp [rings,Score.rest]
@[simp] theorem circle_one (i : Int) : rings (.circle i)=1 := by
  unfold Score.circle
  repeat' split
  all_goals rfl
@[simp] theorem circle_odd (i : Int) : (Score.circle i).u=0 := by
  unfold Score.circle
  repeat' split
  all_goals rfl

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}

theorem Fit.not_free (w : Fit t s p) (e : edge p a b) (v : face t a=free i) : False := by
  obtain ⟨_,_,_,_,x,_⟩ := w.ok e; rw [v] at x;cases x

theorem Strand.circle (h : Strand p l a b) (w : Fit t s p) (e : edge p b a) :
    Circle (l.map t) := by
  obtain ⟨_,_,r,c,u,v⟩ := w.ok (w.flip e)
  exact ⟨r,c,u ▸ v ▸ h.trail w⟩

theorem Scheme.trace (h : Scheme t p l u) (w : Fit t s p) : Trace (l.map t) u := by
  induction h with
  | nil => exact .nil
  | line k a b => exact .line (a ▸ b ▸ k.trail w)
  | ring k e => exact .ring (k.circle w e)
  | add _ _ x y => rw [List.map_append];exact .add x y
  | perm e _ x => exact .perm (e.map _) x

theorem Scheme.rem (h : Scheme t p l u) (w : Fit t s p) :
    Rem (l.map t) u.u (rings u) := by
  induction h with
  | nil => exact .nil
  | line k a b => exact .line (a ▸ b ▸ k.trail w)
  | ring k e => rw [circle_odd,circle_one];exact .ring (k.circle w e)
  | add _ _ x y => rw [List.map_append,rings_add];exact .add x y
  | perm e _ x => exact .perm (e.map _) x

theorem Scheme.mono (h : Scheme t p l u) (m : small p q l) : Scheme t q l u := by
  induction h with
  | nil => exact .nil
  | line k a b => exact .line (k.mono m) a b
  | ring k e => exact .ring (k.mono m) (m _ _ k.ends.2 e)
  | add _ _ x y => exact .add (x (m.le (List.subset_append_left _ _))) (y (m.le (List.subset_append_right _ _)))
  | perm e _ x => exact .perm e (x (m.perm e.symm))

theorem Scheme.within (h : Scheme t p l u) (w : Fit t s p) (n : l.Nodup) : inside p l := by
  induction h with
  | nil => intro a b v;cases v
  | @line l a b i j k g h =>
    intro x y m e
    have f : x≠a := by intro u;subst x;exact w.not_free e g
    have v : x≠b := by intro u;subst x;exact w.not_free e h
    obtain ⟨z,t,m,_⟩ := k.inner w n m f v
    rw [w.one e t];exact m
  | @ring l a b k g =>
    intro x y m e
    by_cases f : x=a
    · subst x;rw [w.one e (w.flip g)];exact k.ends.2
    by_cases v : x=b
    · subst x;rw [w.one e g];exact k.ends.1
    obtain ⟨z,t,m,_⟩ := k.inner w n m f v
    rw [w.one e t];exact m
  | add _ _ x y =>
    intro a b m e
    rcases List.mem_append.mp m with u|u
    · exact List.mem_append_left _ (x (unique n).1 a b u e)
    · exact List.mem_append_right _ (y (unique n).2.1 a b u e)
  | perm e _ x => exact fun a b m l => e.mem_iff.mp (x (e.symm.nodup n) a b (e.mem_iff.mpr m) l)

theorem Scheme.bounds (h : Scheme t p l u) :
    0≤u.k ∧ 0≤u.v ∧ 0≤u.u ∧ 0≤u.l ∧ 0≤rings u ∧
      u.charge≤u.u+2*rings u ∧ (u.charge=u.u+2*rings u → u=Score.rest u.u (rings u)) := by
  have e : 0≤u.k ∧ 0≤u.v ∧ 0≤u.u ∧ 0≤u.l := by
    induction h with
    | nil => decide
    | @line _ _ _ i j =>
      cases i <;> cases j <;> decide
    | ring => unfold Score.circle; repeat' split
              all_goals decide
    | add _ _ x y => simp only [Score.add_k,Score.add_v,Score.add_u,Score.add_l];omega
    | perm _ _ x => exact x
  unfold rings Score.charge
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,by omega,by omega,fun _ => by
    apply Score.ext <;> simp [Score.rest] <;> omega⟩

end Bicolor.Phase.Labels
