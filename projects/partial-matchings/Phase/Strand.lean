import Phase.Ground

/-! A path now records the actual ends used at each junction. Its two outer addresses stay available until the last join. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

inductive Strand (p : Contact) : List Nat → End → End → Prop where
  | atom (x i) : Strand p [x] (x,i) (x,!i)
  | tie {l r a b c d} : Strand p l a b → Strand p r c d → edge p b c → Strand p (l++r) a d

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}

theorem Fit.ne (h : Fit t s p) (e : edge p a b) : a≠b := by
  intro m;subst b
  obtain ⟨_,_,w,_,u,v⟩ := h.ok e
  have := (Raw.Tip.pin.inj (u.symm.trans v)).1
  cases w <;> contradiction

theorem Strand.ends (h : Strand p l a b) : a.1∈l ∧ b.1∈l := by
  induction h with
  | atom => exact ⟨.head _,.head _⟩
  | tie _ _ _ u v => exact ⟨List.mem_append_left _ u.1,List.mem_append_right _ v.2⟩

theorem Strand.reverse (h : Strand p l a b) (w : Fit t s p) : Strand p l.reverse b a := by
  induction h with
  | atom x i => simpa using Strand.atom (p:=p) x (!i)
  | tie _ _ e m n => rw [List.reverse_append];exact .tie n m (w.flip e)

theorem Strand.mono (h : Strand p l a b) (m : small p q l) : Strand q l a b := by
  induction h with
  | atom => exact .atom _ _
  | tie x _ k u v =>
    exact .tie (u (m.le (List.subset_append_left _ _))) (v (m.le (List.subset_append_right _ _)))
      (m _ _ (List.mem_append_left _ x.ends.2) k)

theorem Strand.trail (h : Strand p l a b) (w : Fit t s p) :
    Trail (l.map t) (face t a) (face t b) := by
  induction h with
  | atom x i => cases i
                · exact .inv _
                · exact .leaf _
  | tie _ _ e u v =>
    obtain ⟨_,_,_,_,m,n⟩ := w.ok e
    rw [m] at u
    rw [n] at v
    rw [List.map_append];exact .cat u v

theorem apart (h : (l++r).Nodup) (u : a.1∈l) (v : b.1∈r) : a≠b :=
  fun e => (unique h).2.2 _ u (e.symm ▸ v)

theorem Strand.distinct (h : Strand p l a b) (n : l.Nodup) : a≠b := by
  cases h with
  | atom x i => cases i <;> simp
  | tie m u => exact apart n m.ends.1 u.ends.2

theorem Strand.inner (h : Strand p l a b) (w : Fit t s p) (n : l.Nodup)
    {u : End} (m : u.1∈l) (f : u≠a) (g : u≠b) :
    ∃ v,edge p u v ∧ v.1∈l ∧ v≠a ∧ v≠b := by
  induction h with
  | atom x i =>
    rcases u with ⟨u,z⟩
    have e : u=x := List.mem_singleton.mp m
    subst u; cases i <;> cases z <;> contradiction
  | @tie l r a b c d A B e h k =>
    obtain ⟨nd,nu,_⟩ := unique n
    rcases List.mem_append.mp m with a₀|b₀
    · by_cases x : u=b
      · subst u
        exact ⟨_,e,List.mem_append_right _ B.ends.1,(apart n A.ends.1 B.ends.1).symm,B.distinct nu⟩
      obtain ⟨v,p,q,z,_⟩ := h nd a₀ f x
      exact ⟨v,p,List.mem_append_left _ q,z,apart n q B.ends.2⟩
    · by_cases x : u=c
      · subst u
        exact ⟨_,w.flip e,List.mem_append_left _ A.ends.2,(A.distinct nd).symm,apart n A.ends.2 B.ends.2⟩
      obtain ⟨v,p,q,_,z⟩ := k nu b₀ x g
      exact ⟨v,p,List.mem_append_right _ q,(apart n A.ends.1 q).symm,z⟩

theorem Strand.back (h : Strand p l a b) (w : Fit t s p) (n : l.Nodup)
    (e : edge p b c) (m : c.1∈l) : c=a := by
  apply Classical.byContradiction
  intro q
  obtain ⟨v,f,_,_,g⟩ := h.inner w n m q (w.ne e).symm
  exact g (w.one f (w.flip e))

theorem Strand.connected (h : Strand p l a b) (w : Fit t s p) (e : inside p r) :
    (∀x∈l,x∈r) ∨ (∀x∈l,x∉r) := by
  induction h with
  | atom x i => by_cases h : x∈r <;> simp [h]
  | @tie l k a b c d A B v x y =>
    rcases x with x|x <;> rcases y with y|y
    · exact .inl fun _ u => (List.mem_append.mp u).elim (x _) (y _)
    · exact False.elim (y _ B.ends.1 (e _ _ (x _ A.ends.2) v))
    · exact False.elim (x _ A.ends.2 (e _ _ (y _ B.ends.1) (w.flip v)))
    · exact .inr fun _ u => (List.mem_append.mp u).elim (x _) (y _)

end Bicolor.Phase.Labels
