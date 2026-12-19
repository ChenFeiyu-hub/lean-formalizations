import Phase.RowCount

/-! Two ways to count the very same finite incidence set, indexed by
orientation words and symmetric relations on named end addresses. -/
namespace Bicolor.Phase.Incidence.Board
open Directed
open Reading (Choice)
set_option maxHeartbeats 1500000

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => ((words n).map (false::·))++((words n).map (true::·))

theorem all_words (n : Nat) : Exact (words n) (fun v => v.length=n) := by
  induction n with
  | zero =>
    exact ⟨by simp [words],by simp [words]⟩
  | succ n ih =>
    rw [words]
    refine ⟨List.pairwise_append.mpr ⟨map_distinct ih.distinct (by simp),
        map_distinct ih.distinct (by simp),?_⟩,?_⟩
    · intro x h y m e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      cases e
    · intro v
      cases v with
      | nil => simp
      | cons b v => cases b <;> simp [ih.covers]

def complete (d : Board) (a : Word → Choice) :=
  ∀v∈words d.ids.length,d.ids.map (a v)=v
theorem has_complete (d : Board) : ∃ a,d.complete a := by
  classical
  have h (v : Word) (m : v∈words d.ids.length) :=
    restricted d.ids d.unique (((all_words _).covers v).mp m).symm
  refine ⟨fun v => if p : v∈words d.ids.length then (h v p).choose else fun _ => false,?_⟩
  intro v m;simp only [dif_pos m];exact (h v m).choose_spec

noncomputable def orientationSum (d : Board) (c : Option Nat) (q : Nat) (a : Word → Choice) :=
  Routing.total (fun v => d.term c q (a v)) (words d.ids.length)

variable {d : Board} {c : Option Nat} {q : Nat} {a : Word → Choice}
theorem both (t : d.mode c) (q : Nat) (h : d.complete a) :
    Count (fun z : Word × Contact => d.seen c q z.1 z.2) (d.orientationSum c q a) := by
  have g (v) (m : v∈words d.ids.length) : Count (d.seen c q v) (d.term c q (a v)) := by
    apply (row_count t q (a v)).congr
    intro p
    exact (reads_at (d:=d) q c (a v) p).trans (by rw [h v m])
  apply (Count.rows _ (all_words _).distinct (d.seen c q) _ g).congr
  intro z
  refine ⟨And.right,fun r => ⟨?_,r⟩⟩
  obtain ⟨b,w,_⟩ := r
  rw [←w,(all_words _).covers,List.length_map]

theorem projects (p : Contact) :
    (∃ v,d.seen c q v p) ↔ d.matching c q p := by
  constructor
  · rintro ⟨_,b,_,k⟩;exact ⟨b,k⟩
  · rintro ⟨b,h⟩;exact ⟨_,b,rfl,h⟩

/-- The sum of four-state determinants equals the number of distinct
undirected named contact sets times the exact orientation multiplicity.
No chosen coding or list order appears on the right except its length. -/
theorem exact_count (u : d.lower q) (t : d.mode c) (h : d.complete a) :
    ∃ s,Exact s (d.matching c q) ∧
      d.orientationSum c q a=(s.length:Int)*(2:Int)^(q+rings c) := by
  have g := columns (d.seen c q) (both t q h)
    (fun _ m => preimages u t ((projects _).mp m))
  obtain ⟨s,k,r⟩ := g
  exact ⟨s,⟨k.distinct,fun p => (k.covers _).trans (projects p)⟩,by simpa [Int.natCast_pow] using r⟩

theorem independent (u : d.lower q) (t : d.mode c) {b : Word → Choice}
    (h : d.complete a) (r : d.complete b) : d.orientationSum c q a=d.orientationSum c q b := by
  obtain ⟨s,x,m⟩ := exact_count u t h
  obtain ⟨l,y,n⟩ := exact_count u t r
  rw [m,n,(ext_perm x.distinct y.distinct
    (fun i => (x.covers i).trans (y.covers i).symm)).length_eq]

end Bicolor.Phase.Incidence.Board
