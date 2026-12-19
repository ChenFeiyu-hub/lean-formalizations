import Phase.Atlas
import Phase.Escape

/-! Finite enumerations in the core library. Equality is only required on
the displayed, duplicate-free domain. -/
namespace Bicolor.Phase.Incidence
set_option maxHeartbeats 1200000
variable {α β : Type} {s t : List α}

theorem ext_perm (p : s.Nodup) (q : t.Nodup) (h : ∀x,x∈s ↔ x∈t) : s.Perm t := by
  classical
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact .nil
    | cons x xs => exact False.elim (List.not_mem_nil (h x |>.mpr (.head _)))
  | cons a s ih =>
    have r := List.perm_cons_erase ((h a).mp (.head _))
    obtain ⟨u,v⟩ := List.nodup_cons.mp p
    obtain ⟨w,z⟩ := List.nodup_cons.mp (r.nodup q)
    refine (List.Perm.cons a (ih v z ?_)).trans r.symm
    intro x
    by_cases e : x=a
    · subst x; simp [u,w]
    · simpa [e] using (h x).trans r.mem_iff

theorem distinct_of_map {f : α → β} (p : (s.map f).Nodup) : s.Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp p
    exact List.nodup_cons.mpr ⟨fun k => u (List.mem_map.mpr ⟨_,k,rfl⟩),ih v⟩

theorem map_distinct {f : α → β} (p : s.Nodup)
    (h : ∀x∈s,∀y∈s,f x=f y → x=y) : (s.map f).Nodup := Raw.nd_map p h

theorem permsum (p : s.Perm t) (f : α → Nat) : (s.map f).sum=(t.map f).sum := by
  induction p with
  | nil => rfl
  | cons a _ h => simp [h]
  | swap a b l => simp; omega
  | trans _ _ h k => exact h.trans k

theorem sum_split (s : List α) (f g : α → Nat) :
    (s.map (fun x => f x+g x)).sum=(s.map f).sum+(s.map g).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih];omega

theorem restricted (s : List Nat) (h : s.Nodup) {v : List Bool}
    (e : s.length=v.length) : ∃ a : Nat → Bool,s.map a=v := by
  induction s generalizing v with
  | nil => have t := List.eq_nil_of_length_eq_zero e.symm;subst v;exact ⟨fun _ => true,rfl⟩
  | cons x s ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      obtain ⟨u,p⟩ := List.nodup_cons.mp h
      obtain ⟨a,r⟩ := ih p (Nat.succ.inj e)
      let b : Nat → Bool := fun i => if i=x then y else a i
      have w : s.map b=s.map a :=
        List.map_congr_left (fun i t => by have k : i≠x := fun c => u (c ▸ t); simp [b,k])
      exact ⟨b,by rw [List.map_cons,w,r];simp [b]⟩

end Bicolor.Phase.Incidence
