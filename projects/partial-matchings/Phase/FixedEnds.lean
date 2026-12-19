import Phase.CleanPrice

/-! The miss penalty holds on a given matching itself. At equality each across segment of length one or three is joined to its own opposite end. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

def closes (t : Nat → Tile) (p : Contact) (l : List Nat) :=
  ∀ x∈l,keep (t x)=false → p x false x true

theorem length_all (d : List Tile) :
    (d.length:Int)=(clean d).length+s1 d+s3 d := by
  induction d with
  | nil => rfl
  | cons x r ih =>
    match x with
    | across c 0 | across c 1 | across c (n+2) | plain _ | skew _ _ =>
      simp [clean,keep,s1,s3,d1,d3,total] at ih ⊢ <;> omega

theorem clean_when {d : List Tile} (v : s1 d+s3 d=0) : clean d=d := by
  have y := length_all d
  exact List.Sublist.eq_of_length (List.filter_sublist) (by omega)

theorem no_candidate (v : s1 (l.map t)+s3 (l.map t)=0) : closes t p l := by
  intro x m e
  have j := clean_ok _ (t x) (show t x∈clean (l.map t) by rw [clean_when v];exact List.mem_map_of_mem m)
  rw [e] at j;contradiction

theorem Strand.one_piece (k : Strand p l a b) (m : l=[x]) :
    ∃i,a=(x,i) ∧ b=(x,!i) := by
  cases k with
  | atom y i => cases m;exact ⟨_,rfl,rfl⟩
  | tie z v =>
    have i := z.nonempty
    have j := v.nonempty
    have := congrArg List.length m
    rw [List.length_append,List.length_cons,List.length_nil] at this;omega

theorem Scheme.failures (g : Scheme t p l u) (w : Fit t s p) :
    ∃ i j k, Misses (l.map t) u i j k ∧ (i+j=0 → closes t p l) := by
  induction g with
  | nil => exact ⟨_,_,_,.nil,by simp [closes]⟩
  | line m v r => exact ⟨_,_,_,.line (v ▸ r ▸ m.trail w),fun e => no_candidate e⟩
  | @ring l a b m k =>
    have c := m.circle w k
    by_cases u : clean (l.map t)=[]
    · have h := length_all (l.map t)
      rw [u,List.length_map,List.length_nil] at h
      have q := m.nonempty
      by_cases e : s1 (l.map t)+s3 (l.map t)=1
      · refine ⟨_,_,_,.solo c u e,?_⟩
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by omega)
        obtain ⟨i,rfl,rfl⟩ := m.one_piece rfl
        intro _ y v _
        have := List.mem_singleton.mp v
        subst y;cases i
        · exact w.flip k
        · exact k
      · exact ⟨_,_,_,.whole c u (by omega),by intro v;omega⟩
    · exact ⟨_,_,_,.other c u,fun e => no_candidate e⟩
  | perm e _ ih =>
    obtain ⟨i,j,k,z,h⟩ := ih
    exact ⟨_,_,_,.perm (e.map _) z,fun g x v => h g x (e.mem_iff.mpr v)⟩
  | add _ _ x y =>
    obtain ⟨_,_,_,g,f⟩ := x
    obtain ⟨_,_,_,r,k⟩ := y
    have := g.sign;have := r.sign
    rw [List.map_append]
    refine ⟨_,_,_,g.add r,?_⟩
    intro v x h
    rcases List.mem_append.mp h with h|h
    · exact f (by omega) x h
    · exact k (by omega) x h

theorem direct_on_labels {d : List Tile} {w : evenSides d} {z : Short}
    (a : (l.map t).Perm d) (o : Listed (book d w) z) (v : paid t l (answer d w z) p) :
    closes t p l := by
  obtain ⟨h,g⟩ := v
  obtain ⟨_,_,_,q,c⟩ := g.failures h
  have i := ((q.perm a).lower w).2
  have j := q.sign
  rw [o.best_score] at i
  exact c (by omega)

end Bicolor.Phase.Labels
