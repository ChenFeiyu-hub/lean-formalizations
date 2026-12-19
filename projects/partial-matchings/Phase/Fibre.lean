import Phase.Reading

/-! Exact cardinality after forgetting directions. No enumeration of edge
orderings or edit scripts is involved. A Code is indexed in a fixed
reference order, one word per actual component. -/
namespace Bicolor.Phase.Reading
set_option maxHeartbeats 1500000

variable {ws : List Walk} {v : Code} {f g : Choice}

def restrictedEq (ws : List Walk) (f g : Choice) := ∀ n∈names ws, f n=g n

theorem same_code : encode ws f=encode ws g ↔ restrictedEq ws f g := by
  rw [encode,encode,List.map_inj_left]
  simp only [Walk.code,List.map_inj_left,restrictedEq,names,List.mem_flatMap]
  constructor
  · rintro h n ⟨w,m,k⟩
    exact h w m n k
  · exact fun h w m n k => h n ⟨w,m,k⟩

theorem restrict_code (w : Walk) (h : ∀ n ∈ w.names,f n=g n) : w.code f=w.code g :=
  List.map_inj_left.mpr h

private theorem assign {l : List Nat} {r : List Bool}
    (p : l.Nodup) (h : l.length=r.length) : ∃ f : Choice,l.map f=r := by
  induction l generalizing r with
  | nil =>
    have t : r=[] := by simpa using h.symm
    exact ⟨fun _ => false,by simp [t]⟩
  | cons n l ih =>
    obtain ⟨d,q⟩ := List.nodup_cons.mp p
    cases r with
    | nil => simp at h
    | cons b r =>
      obtain ⟨f,e⟩ := ih q (by simpa using h)
      let t := fun m => if m=n then b else f m
      have z : l.map t=l.map f := by
        apply List.map_inj_left.mpr
        intro a m
        have k : a≠n := fun u => d (u ▸ m)
        simp [t,k]
      exact ⟨t,by rw [List.map_cons,z,e];simp [t]⟩

private theorem cons_code {w : Walk} {t : Bool}
    (p : (names (w::ws)).Nodup)
    (ih : (names ws).Nodup → ∀ v∈readings ws,∃ f,encode ws f=v)
    (m : v∈readings ws) :
    ∃ f,encode (w::ws) f=w.read t::v := by
  change (w.names++names ws).Nodup at p
  obtain ⟨u,z,r⟩ := List.pairwise_append.mp p
  obtain ⟨f,e⟩ := assign (r:=w.read t) u (by simp [Walk.read,Walk.names])
  obtain ⟨g,y⟩ := ih z v m
  let a := fun n => if n∈w.names then f n else g n
  have hl : w.code a=w.code f := restrict_code _ (by intro n h;simp [a,h])
  have hr : encode ws a=encode ws g := by
    apply same_code.mpr
    intro n h
    have k : n∉w.names := fun d => r n d n h rfl
    simp [a,k]
  exact ⟨a,by change w.code a::encode ws a=_; rw [hl,hr,y];exact congrArg (·::v) e⟩

theorem realizes (p : (names ws).Nodup) : ∀ v∈readings ws,∃ f,encode ws f=v := by
  induction ws with
  | nil =>
    intro v h
    have e : v=[] := by simpa [readings] using h
    exact ⟨fun _ => true,e.symm⟩
  | cons w ws ih =>
    intro v m
    rw [readings] at m
    split at m
    · rcases List.mem_append.mp m with h|h
      · obtain ⟨s,z,rfl⟩ := List.mem_map.mp h
        exact cons_code p ih z
      · obtain ⟨s,z,rfl⟩ := List.mem_map.mp h
        exact cons_code p ih z
    · obtain ⟨s,z,rfl⟩ := List.mem_map.mp m
      exact cons_code p ih z

def fibre (ws : List Walk) (q : Nat) (v : Code) :=
  ∃ f,encode ws f=v ∧ compatible ws f ∧ contrary ws f=q

/-- The minimum is attained for every system of disjoint labels. -/
theorem attain (p : (names ws).Nodup) : ∃ f,compatible ws f ∧ contrary ws f=odds ws := by
  have h : 0<(readings ws).length := by rw [count];exact Nat.pow_pos (by decide)
  obtain ⟨v,m⟩ := List.exists_mem_of_length_pos h
  obtain ⟨f,rfl⟩ := realizes p v m
  exact ⟨f,(membership ws f).mp m⟩

/-- This is a finite enumeration with no repetitions of the actual labelled
orientations, modulo irrelevant function values outside their domains. -/
theorem fibre_exact (p : (names ws).Nodup) :
    (readings ws).Nodup ∧ (readings ws).length=2^(odds ws+circles ws) ∧
    (∀ v, v∈readings ws ↔ fibre ws (odds ws) v) ∧
    (∀ f g, encode ws f=encode ws g ↔ restrictedEq ws f g) := by
  refine ⟨distinct ws,count ws,?_,fun _ _ => same_code⟩
  intro v
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := realizes p v h
    exact ⟨_,rfl,(membership _ _).mp h⟩
  · rintro ⟨f,rfl,h⟩;exact (membership _ _).mpr h

/-- At the proven lower bound on odd paths, all counted orientations have
the desired number of odd paths and no reversed unlike-colour path. -/
theorem at_bound {q : Nat} (bound : q≤odds ws) :
    fibre ws q v ↔ q=odds ws ∧ fibre ws (odds ws) v := by
  constructor
  · rintro ⟨t,z,h,e⟩
    have u := contrary_min ws t h
    exact ⟨by omega,t,z,h,by omega⟩
  · rintro ⟨rfl,h⟩;exact h

/-- Sum of fibre sizes on an arbitrary finite presentation with the same
two optimal statistics. The list entries can include the named pairing. -/
theorem double_count {α : Type} (l : List α) (tour : α → List Walk) (q c : Nat)
    (ok : ∀ a∈l, odds (tour a)=q ∧ circles (tour a)=c) :
    (l.flatMap (fun a => (readings (tour a)).map (fun v => (a,v)))).length =
      l.length * 2^(q+c) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have u := ok a (.head _)
    specialize ih (fun b h => ok b (.tail _ h))
    rw [List.flatMap_cons,List.length_append,List.length_map,count,u.1,u.2,ih,
      List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

end Bicolor.Phase.Reading
