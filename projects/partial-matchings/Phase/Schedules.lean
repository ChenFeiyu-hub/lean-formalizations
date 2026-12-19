import Phase.Transitions

/-! Exhaustiveness and uniqueness of labelled path schedules. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node

variable {q : Jobs} {l : Edges} {n : Nat} {a b : Code} {u : Job} {f : Map}

theorem records_cons {x y} :
    records f ((x,y)::a) ↔ f x=y ∧ records f a := by simp [records]

theorem sched_cons {c : Code} :
    c∈schedules (n+1) (u::q) l ↔ ∃ e∈row u.2 l,
      ∃ v∈schedules n (next e q) (l.erase e),c=(u.1,e.label)::v := by
  rw [schedules]
  simp [List.mem_flatMap,List.mem_map,eq_comm]

theorem legal_empty (f : Map) : legal [] [] f :=
  ⟨.refl _,fun _ => 0,by simp [inputs]⟩

theorem legal_iff (h : fresh q l) (fuel : l.length=n) (f : Map) :
    legal q l f ↔ ∃ c∈schedules n q l,records f c := by
  induction n generalizing q l with
  | zero =>
    have z := List.eq_nil_of_length_eq_zero fuel
    subst l
    cases q with
    | nil => simp [legal_empty,schedules,records]
    | cons => simp [legal,bijective,inputs,schedules]
  | succ n ih =>
    cases q with
    | nil =>
      cases l
      · simp at fuel
      · simp [no_source (List.cons_ne_nil _ _),schedules]
    | cons u q =>
      rw [good_step h]
      constructor
      · rintro ⟨e,v,g,b⟩
        have k := (row_iff.mp v).1
        obtain ⟨c,t,w⟩ := (ih (h.step k) (by rw [List.length_erase_of_mem k,fuel];omega)).mp b
        exact ⟨_,sched_cons.mpr ⟨_,v,_,t,rfl⟩,records_cons.mpr ⟨g,w⟩⟩
      · rintro ⟨c,m,r⟩
        obtain ⟨e,v,a,t,rfl⟩ := sched_cons.mp m
        have k := (row_iff.mp v).1
        obtain ⟨s,z⟩ := records_cons.mp r
        exact ⟨_,v,s,(ih (h.step k) (by rw [List.length_erase_of_mem k,fuel];omega)).mpr ⟨_,t,z⟩⟩

theorem unique_edges (h : fresh q l) : (l.map Edge.label).Nodup :=
  (List.pairwise_append.mp h).2.1

theorem no_duplicates (h : fresh q l) (n : Nat) : (schedules n q l).Nodup := by
  induction n generalizing q l with
  | zero => cases q <;> cases l <;> simp [schedules]
  | succ n ih =>
    cases q with
    | nil => cases l <;> simp [schedules]
    | cons u q =>
      rw [schedules]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro e v
        exact Raw.nd_map (ih (h.step (row_iff.mp v).1)) (by simp)
      · have nd : ((row u.2 l).map Edge.label).Nodup :=
          (unique_edges h).sublist (List.filter_sublist.map _)
        apply (List.pairwise_map.mp nd).imp
        intro x y ne a v b w
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp w
        exact fun t => ne (congrArg Prod.snd (List.cons.inj t).1)

theorem record_keys (m : a∈schedules n q l) :
    (a.map Prod.fst).Perm ((inputs q l).map Prod.fst) ∧
    (a.map Prod.snd).Perm (l.map Edge.label) := by
  induction n generalizing a q l with
  | zero =>
    cases q <;> cases l <;> simp [schedules] at m
    subst a;exact ⟨.refl _,.refl _⟩
  | succ n ih =>
    cases q with
    | nil =>
      cases l <;> simp [schedules] at m
      subst a;exact ⟨.refl _,.refl _⟩
    | cons u q =>
      obtain ⟨e,v,c,t,rfl⟩ := sched_cons.mp m
      have k := (row_iff.mp v).1
      obtain ⟨x,y⟩ := ih t
      exact ⟨(x.trans ((next_perm k q).symm.map _)).cons _,
        (y.cons _).trans ((List.perm_cons_erase k).symm.map Edge.label)⟩

theorem produces (h : fresh q l) (m : a∈schedules n q l) : ∃ f,records f a := by
  induction n generalizing a q l with
  | zero =>
    cases q <;> cases l <;> simp [schedules] at m
    subst a;exact ⟨fun _ => 0,by simp [records]⟩
  | succ n ih =>
    cases q with
    | nil =>
      cases l <;> simp [schedules] at m
      subst a;exact ⟨fun _ => 0,by simp [records]⟩
    | cons u q =>
      obtain ⟨e,v,c,t,rfl⟩ := sched_cons.mp m
      have k := (row_iff.mp v).1
      obtain ⟨f,r⟩ := ih (h.step k) t
      refine ⟨fun x => if x=u.1 then e.label else f x, records_cons.mpr ⟨by simp,?_⟩⟩
      intro x p
      have w := (record_keys t).1.mem_iff.mp (List.mem_map.mpr ⟨_,p,rfl⟩)
      obtain ⟨z,g,k'⟩ := List.mem_map.mp w
      have d : x.1≠u.1 := k' ▸ h.separate k g
      simp [d,r x p]

theorem canonical (h : fresh q l) (s : a∈schedules n q l) (t : b∈schedules n q l)
    (ra : records f a) (rb : records f b) : a=b := by
  induction n generalizing a b q l with
  | zero =>
    cases q <;> cases l <;> simp [schedules] at s t
    exact s.trans t.symm
  | succ n ih =>
    cases q with
    | nil =>
      cases l <;> simp [schedules] at s t
      exact s.trans t.symm
    | cons u q =>
      obtain ⟨x,v,c,p,rfl⟩ := sched_cons.mp s
      obtain ⟨y,w,d,k,rfl⟩ := sched_cons.mp t
      obtain ⟨e,m⟩ := records_cons.mp ra
      obtain ⟨j,g⟩ := records_cons.mp rb
      have i := (row_iff.mp v).1
      have eq := Raw.nd_inj (unique_edges h) _ i _ (row_iff.mp w).1 (e.symm.trans j)
      subst y
      rw [ih (h.step i) p k m g]

theorem same_restricted (m : a∈schedules n q l) (r : records f a) {g : Map} :
    records g a ↔ ∀ x∈inputs q l, f x.1=g x.1 := by
  constructor
  · intro w x v
    have h := (record_keys m).1.mem_iff.mpr (List.mem_map.mpr ⟨_,v,rfl⟩)
    obtain ⟨z,u,e⟩ := List.mem_map.mp h
    rw [←e,r _ u,w _ u]
  · intro h z v
    have k := (record_keys m).1.mem_iff.mp (List.mem_map.mpr ⟨_,v,rfl⟩)
    obtain ⟨x,u,e⟩ := List.mem_map.mp k
    rw [←e,←h _ u,e,r z v]

end Bicolor.Phase.Directed
