import Phase.FragmentCount

/-! Finite products and disjoint unions. A later choice may depend on
the actual labels used earlier, provided its cardinality is fixed. -/
namespace Bicolor.Phase.Incidence.Count
set_option maxHeartbeats 1500000
variable {α β : Type} {P Q : α → Prop} {k n : Int}

theorem dependent (p : Count P k) {T : α → β → Prop}
    (h : ∀ x,P x → Count (T x) n) :
    Count (fun z : α × β => P z.1 ∧ T z.1 z.2) (k*n) := by
  obtain ⟨s,e,rfl⟩ := p
  have t := rows s e.distinct T (fun _ => n) (fun x m => h x ((e.covers _).mp m))
  rw [total_const] at t
  exact t.congr (fun z => and_congr_left fun _ => e.covers z.1)

theorem times (p : Count P k) {V : β → Prop} (q : Count V n) :
    Count (fun z : α × β => P z.1 ∧ V z.2) (k*n) :=
  p.dependent (T:=fun _ => V) (fun _ _ => q)

theorem unit (v : α) : Count (fun x => x=v) 1 :=
  ⟨[v],⟨by simp,by simp⟩,rfl⟩

theorem union (h : Count P k) (p : Count Q n) (e : ∀x,P x → Q x → False) :
    Count (fun x => P x ∨ Q x) (k+n) := by
  obtain ⟨s,u,rfl⟩ := h
  obtain ⟨t,v,rfl⟩ := p
  refine ⟨s++t,⟨List.pairwise_append.mpr ⟨u.distinct,v.distinct,?_⟩,?_⟩,by simp⟩
  · intro a m b w z;subst b;exact e _ ((u.covers _).mp m) ((v.covers _).mp w)
  · intro x;rw [List.mem_append,u.covers,v.covers]

theorem via (h : Count P k) (f : α → β) (inj : ∀x y,f x=f y → x=y) :
    Count (fun y => ∃x,P x ∧ f x=y) k := by
  obtain ⟨s,u,rfl⟩ := h
  refine ⟨s.map f,⟨map_distinct u.distinct (fun x _ y _ => inj x y),?_⟩,by simp⟩
  intro y;simp only [List.mem_map,u.covers]

end Bicolor.Phase.Incidence.Count
