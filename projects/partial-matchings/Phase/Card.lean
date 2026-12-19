import Phase.Necklace

/-! Duplicate-free counts of finite predicates. Row and column sums
are both proved against actual finite lists, with no counting axioms. -/
namespace Bicolor.Phase.Incidence
open Routing
set_option maxHeartbeats 1700000

variable {α β : Type}
structure Exact (s : List α) (P : α → Prop) : Prop where
  distinct : s.Nodup
  covers : ∀ x,x∈s ↔ P x

def Count (P : α → Prop) (z : Int) := ∃ s,Exact s P ∧ (s.length:Int)=z

namespace Count
variable {P Q : α → Prop} {k n : Int}
theorem unique (p : Count P k) (q : Count P n) : k=n := by
  obtain ⟨s,u,rfl⟩ := p
  obtain ⟨t,v,rfl⟩ := q
  rw [(ext_perm u.distinct v.distinct (fun x => (u.covers x).trans (v.covers x).symm)).length_eq]

theorem congr (p : Count P k) (h : ∀ x,P x ↔ Q x) : Count Q k := by
  obtain ⟨s,h₀,r⟩ := p
  exact ⟨s,⟨h₀.distinct,fun i => (h₀.covers _).trans (h i)⟩,r⟩

theorem zero (h : ∀ x,¬P x) : Count P 0 :=
  ⟨[],⟨by simp,fun x => by simp [h x]⟩,rfl⟩

/-- Transport a list through an exact correspondence, with arbitrary
codings outside the finite domain. -/
theorem transport {P : β → Prop} [Nonempty β] (s : List α) (p : s.Nodup)
    (R : α → β → Prop)
    (src : ∀x∈s,∃ y,R x y)
    (dst : ∀y,P y ↔ ∃ x∈s,R x y)
    (inj : ∀x∈s,∀u∈s,∀y,R x y → R u y → x=u)
    (funct : ∀x∈s,∀y v,R x y → R x v → y=v) : Count P (s.length:Int) := by
  classical
  let f := fun x => if h : x∈s then (src x h).choose else Classical.choice (inferInstance : Nonempty β)
  have good (x : α) (m : x∈s) : R x (f x) := by
    unfold f;rw [dif_pos m];exact (src x m).choose_spec
  refine ⟨s.map f,⟨map_distinct p ?_,?_⟩,by simp⟩
  · intro x m u t z
    exact inj _ m _ t _ (good x m) (z.symm ▸ good u t)
  · intro y
    rw [dst]
    constructor
    · intro h
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
      exact ⟨x,m,good x m⟩
    · rintro ⟨x,m,h⟩
      exact List.mem_map.mpr ⟨_,m,funct _ m _ _ (good x m) h⟩

theorem rows (s : List α) (p : s.Nodup) (T : α → β → Prop) (w : α → Int)
    (h : ∀ x∈s,Count (T x) (w x)) :
    Count (fun z : α × β => z.1∈s ∧ T z.1 z.2) (total w s) := by
  induction s with
  | nil => exact zero (by simp)
  | cons x s ih =>
    obtain ⟨k,v⟩ := List.nodup_cons.mp p
    obtain ⟨u,e,a⟩ := h _ (.head _)
    obtain ⟨t,d,b⟩ := ih v (fun y m => h y (.tail _ m))
    refine ⟨u.map (Prod.mk x)++t,⟨?_,?_⟩,by
      rw [List.length_append,List.length_map,Int.natCast_add,a,b];rfl⟩
    · refine List.pairwise_append.mpr ⟨map_distinct e.distinct (by simp),d.distinct,?_⟩
      intro l m r n z
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
      subst r;exact k ((d.covers _).mp n).1
    · rintro ⟨y,r⟩
      rw [List.mem_append,d.covers,List.mem_cons,List.mem_map]
      simp [e.covers]
      constructor
      · rintro (⟨q,rfl⟩|⟨m,q⟩)
        · exact ⟨.inl rfl,q⟩
        · exact ⟨.inr m,q⟩
      · rintro ⟨rfl|m,q⟩
        · exact .inl ⟨q,rfl⟩
        · exact .inr ⟨m,q⟩

theorem swap {T : α → β → Prop} (h : Count (fun z : α × β => T z.1 z.2) k) :
    Count (fun z : β × α => T z.2 z.1) k := by
  obtain ⟨s,e,rfl⟩ := h
  refine ⟨s.map Prod.swap,⟨map_distinct e.distinct ?_,?_⟩,by simp⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ w
    exact congrArg Prod.swap w
  · rintro ⟨x,y⟩
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨u,v⟩,m,w⟩
      have q : (u,v)=(y,x) := congrArg Prod.swap w
      rw [q] at m
      exact (e.covers _).mp m
    · intro g;exact ⟨(y,x),(e.covers _).mpr g,rfl⟩

end Count

theorem deduplicate (s : List α) : ∃ l,Exact l (fun x => x∈s) := by
  classical
  induction s with
  | nil => exact ⟨[],⟨by simp,fun _ => Iff.rfl⟩⟩
  | cons a s ih =>
    obtain ⟨l,p⟩ := ih
    by_cases h : a∈l
    · refine ⟨l,p.distinct,fun x => (p.covers _).trans ?_⟩
      rw [List.mem_cons]
      exact ⟨Or.inr,fun q => q.elim (fun k => k.symm ▸ (p.covers _).mp h) id⟩
    · exact ⟨a::l,List.nodup_cons.mpr ⟨h,p.distinct⟩,
        fun x => by rw [List.mem_cons,List.mem_cons,p.covers]⟩

theorem total_const (s : List α) (z : Int) : total (fun _ => z) s=(s.length:Int)*z := by
  induction s with
  | nil => simp [total]
  | cons a s ih => rw [total,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_comm]

theorem columns (T : α → β → Prop) {k z : Int}
    (all : Count (fun v : α × β => T v.1 v.2) k)
    (one : ∀y,(∃x,T x y) → Count (fun x => T x y) z) :
    ∃ t,Exact t (fun y => ∃x,T x y) ∧ k=(t.length:Int)*z := by
  have rev := Count.swap (T:=T) all
  obtain ⟨u,d,_⟩ := all
  obtain ⟨t,h⟩ := deduplicate (u.map Prod.snd)
  have e : Exact t (fun y => ∃x,T x y) := by
    refine ⟨h.distinct,?_⟩
    intro y
    rw [h.covers,List.mem_map]
    constructor
    · rintro ⟨⟨x,v⟩,m,r⟩
      change v=y at r;subst v;exact ⟨x,(d.covers _).mp m⟩
    · rintro ⟨x,r⟩;exact ⟨(x,y),(d.covers _).mpr r,rfl⟩
  refine ⟨t,e,?_⟩
  have v := Count.rows t e.distinct (fun y x => T x y) (fun _ => z)
    (fun y m => one y ((e.covers _).mp m))
  rw [total_const] at v
  exact (rev.congr fun p => ⟨fun m => ⟨(e.covers _).mpr ⟨_,m⟩,m⟩,And.right⟩).unique v

end Bicolor.Phase.Incidence
