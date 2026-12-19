import Phase.Rename

/-! Project an actual matching onto the two parts of the colour graph. Every named socket stays within its own part. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}

theorem Scheme.divide (h : Scheme t p (l++r) u) (w : Fit t (l++r) p) (m : inside p l) :
    ∃ x y,Scheme t (cut p l) l x ∧ Scheme t (cut p r) r y ∧ u=x+y := by
  obtain ⟨a,b,x,y,e,g,k,h₁,h₂,v⟩ := h.split w w.nd m
  obtain ⟨n,d,f⟩ := unique (e.nodup w.nd)
  have c : a.Perm l := by
    refine ext_perm n (unique w.nd).1 (fun x => ⟨fun p => g p,?_⟩)
    intro z
    exact (List.mem_append.mp (e.mem_iff.mp (List.mem_append_left _ z))).resolve_right (fun y => k _ y z)
  have j : b.Perm r := (List.perm_append_left_iff _).mp ((c.symm.append_right b).trans e.symm)
  exact ⟨_,_,(h₁.perm c).mono localize,(h₂.perm j).mono localize,v⟩

theorem inside_one {a : List Tile} {w : Bool} (m : x∈l) (d : (l.map t)=a.filter (group w))
    (e : face t (x,i)=pin j k) : k=w := by
  have h := List.mem_map_of_mem (f:=t) m
  rw [d] at h
  have v := (List.mem_filter.mp h).2
  change endAt (t x) i=pin j k at e
  generalize t x=y at e v
  cases y with
  | plain b =>
    cases b with
    | bar => simp [group] at v
    | loop _ c _ | tail _ c _ =>
      cases i <;> simp [group,endAt,Tile.L,Tile.R,Raw.K.L,Raw.K.R] at v e <;> simp_all
  | skew => simp [group] at v
  | across c _ => cases i <;> simp [group,endAt,Tile.L,Tile.R] at v e <;> simp_all

theorem parts_inside {d : List Tile} (w : Fit t (l++r) p) (a : l.map t=(parts d).1)
    (b : r.map t=(parts d).2) : inside p l := by
  intro i j h e
  obtain ⟨_,v,s,c,f,g⟩ := w.ok e
  rcases List.mem_append.mp v with m|m
  · exact m
  by_cases z : bridges d=0
  · simp only [parts,z,↓reduceIte] at a b
    have k := inside_one h a f
    have q := inside_one m b g
    simp [k] at q
  · simp [parts,z] at b;rw [b] at m;cases m

theorem ring_bound {d : List Tile} (a : l.map t=d) (w : Scheme t p l u) :
    (Board.rings (anchor d):Int)≤rings u := by
  have z := w.bounds.2.2.2.2.1
  cases e : anchor d with
  | none => exact z
  | some v =>
    obtain ⟨m,k⟩ := place e
    have q : no_free t l := by
      intro i h j f
      have s := List.mem_map_of_mem (f:=t) h
      rw [a,←recover d] at s
      obtain ⟨x,b,r⟩ := List.mem_map.mp s
      exact k (x,i.2) b j (by simp only [face,r];exact f)
    have e : rings u≠0 := by
      intro x
      rw [w.none_left q x,List.map_nil] at a
      subst d;cases m
    change (1:Int)≤_
    omega

theorem Scheme.lower {d : List Tile} (h : Scheme t p l u) (w : Fit t l p)
    (a : l.map t=d) : oddMin d≤u.u ∧ (Board.rings (anchor d):Int)≤rings u := by
  exact ⟨a ▸ (h.rem w).lower_odd (trace_even (h.trace w)),ring_bound a h⟩

theorem side_sums {d : List Tile} (h : evenSides d) :
    oddMin (parts d).1+oddMin (parts d).2=oddMin d ∧
    (Board.rings (anchor (parts d).1):Int)+Board.rings (anchor (parts d).2)=closedCount d := by
  have := q_sum h
  have := c_sum d
  have := nonnegQ (parts d).1
  have := nonnegQ (parts d).2
  have := nonnegQ d
  have := nonnegC d
  omega

end Bicolor.Phase.Labels
