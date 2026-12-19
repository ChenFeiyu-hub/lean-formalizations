import Bicolor.Realization
import Lean

/-! Paper I. This file is an independent extension of the unchanged Bicolor library.
The list counts six-entry vectors, never functions, edge tables or scripts. -/
namespace Bicolor.PaperI
open Raw Edits Routing
set_option maxHeartbeats 1000000

def regulars (x : Cut) : List Short :=
  (List.range (x.width.toNat + 1)).map (fun n : Nat => x.regular (n : Int))

local instance twinDecision (x : Cut) : Decidable x.Twin := by
  unfold Cut.Twin
  infer_instance

def catalogue (x : Cut) : List Short :=
  if x.Twin then x.alternate :: regulars x else regulars x

theorem mem_regulars (x : Cut) (s : Short) :
    s ∈ regulars x ↔ ∃ t : Int, 0 ≤ t ∧ t ≤ x.width ∧ s = x.regular t := by
  have hw := x.width_info.1
  simp only [regulars, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, by omega, rfl⟩
  · rintro ⟨t, ht, hw', rfl⟩
    exact ⟨t.toNat, by omega, by rw [Int.toNat_of_nonneg ht]⟩

theorem mem_catalogue (x : Cut) (s : Short) : s ∈ catalogue x ↔ Layer x s := by
  unfold catalogue
  split
  · rename_i h
    rw [List.mem_cons, mem_regulars]
    simp [Layer, h, or_comm]
  · rename_i h
    simp [Layer, h, mem_regulars]

theorem catalogue_nodup (x : Cut) : (catalogue x).Nodup := by
  have n : (regulars x).Nodup := by
    unfold regulars
    refine nd_map List.nodup_range ?_
    intro i _ j _ he
    have eq := regular_injective he
    omega
  unfold catalogue
  split
  · refine List.nodup_cons.mpr ⟨?_, n⟩
    intro hm
    obtain ⟨t, _, _, he⟩ := (mem_regulars _ _).mp hm
    exact regular_ne_alternate x t he.symm
  · exact n

theorem catalogue_length (x : Cut) :
    (catalogue x).length = x.width.toNat + 1 + (if x.Twin then 1 else 0) := by
  by_cases h : x.Twin <;> simp [catalogue, regulars, h]

/-- A listed vector, in a given record, must still pass BOTH residual tests. -/
theorem record_iff {x : Cut} (y : Completion x) :
    y.cost = x.value ↔ y.s ∈ catalogue x ∧
      y.w.u = q x.a x.b (y.s.M x) ∧ y.w.L = y.s.C x := by
  rw [mem_catalogue]
  constructor
  · intro h
    exact ⟨y.optimal_layer h, (y.equality.mp h).2.2⟩
  · rintro ⟨l, u, v⟩
    obtain ⟨z, hs, hz⟩ := l.attain
    obtain ⟨he, hh, _⟩ := z.equality.mp hz
    rw [hs] at he hh
    exact y.equality.mpr ⟨he, hh, u, v⟩

/-- On the optimal set, just the two totals distinguish all short vectors. -/
theorem layer_unique {x : Cut} {s t : Short}
    (a : Layer x s) (b : Layer x t) (k : s.k = t.k) (v : fours s = fours t) :
    s = t := by
  rcases a with ⟨i, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases b with ⟨j, _, _, rfl⟩ | ⟨_, rfl⟩
  · simp only [fours, regular_j] at v
    have e : (x.regular i).h = (x.regular j).h := rfl
    have f : (x.regular i).p = (x.regular j).p := rfl
    rw [show i = j by omega]
  · simp [Cut.regular, Cut.alternate] at k
    omega
  · simp [Cut.regular, Cut.alternate] at k
    omega
  · rfl

/-- The condition on a given physical completion is independent of which
    compatible projection is used.  No uniqueness of projection is assumed. -/
theorem physical_iff {p : Problem} {a : Analysis p} (z : Presented a)
    (y : Completion a.cut) (t : Stats y z.spectrum) :
    Minimum (Reaches (full p.f p.g z.cs)) id a.cut.value ↔
      y.s ∈ catalogue a.cut ∧
      total oddP z.spectrum = q a.cut.a a.cut.b (y.s.M a.cut) ∧
      total big z.spectrum = y.s.C a.cut := by
  obtain ⟨_, b, _⟩ := a.split.hidden.parts
  have m := (a.after b z).price.exact (z.valid.simple p.distinct)
  rw [(a.ledger b z y t).account] at m
  rw [t.odd, t.long, ← record_iff]
  constructor
  · intro h
    obtain ⟨i, u, hi⟩ := h.2
    obtain ⟨j, v, hj⟩ := m.2
    have lo := m.1 i u
    have hi' := h.1 j v
    rw [hi] at lo
    rw [hj] at hi'
    exact Int.le_antisymm lo hi'
  · intro eq
    rw [← eq]
    exact m

/-- A recognizer using only the four observed component totals. -/
def agrees (x : Cut) (k h u l : Int) (s : Short) : Bool :=
  decide (k = s.k ∧ h = fours s ∧ u = q x.a x.b (s.M x) ∧ l = s.C x)

def decode (x : Cut) (k h u l : Int) : List Short :=
  (catalogue x).filter (agrees x k h u l)

theorem decoded {x : Cut} {k h u l : Int} {s : Short} :
    s ∈ decode x k h u l ↔ s ∈ catalogue x ∧
      k = s.k ∧ h = fours s ∧ u = q x.a x.b (s.M x) ∧ l = s.C x := by
  simp [decode, agrees]

theorem decode_unique {x : Cut} {k h u l : Int} {s t : Short}
    (hs : s ∈ decode x k h u l) (ht : t ∈ decode x k h u l) : s = t := by
  obtain ⟨a, i, j, _⟩ := decoded.mp hs
  obtain ⟨b, m, n, _⟩ := decoded.mp ht
  exact layer_unique ((mem_catalogue _ _).mp a) ((mem_catalogue _ _).mp b)
    (i.symm.trans m) (j.symm.trans n)

theorem decode_length (x : Cut) (k h u l : Int) : (decode x k h u l).length ≤ 1 := by
  have nd : (decode x k h u l).Nodup := (catalogue_nodup x).sublist (List.filter_sublist)
  cases e : decode x k h u l with
  | nil => simp
  | cons s rest =>
    cases rest with
    | nil => simp
    | cons t more =>
      have eq : s = t := decode_unique (x:=x) (k:=k) (h:=h) (u:=u) (l:=l)
        (by rw [e]; simp) (by rw [e]; simp)
      rw [e, eq] at nd
      simp at nd

/-- No hidden Completion record in the test. Given the cut and the spectrum
    of the components touching it, the sole accepted layer exists iff optimal. -/
theorem four_counts_iff {p : Problem} {a : Analysis p} (z : Presented a) :
    Minimum (Reaches (full p.f p.g z.cs)) id a.cut.value ↔
      (decode a.cut (total tiny z.spectrum) (total square z.spectrum)
        (total oddP z.spectrum) (total big z.spectrum)).length = 1 := by
  let out := decode a.cut (total tiny z.spectrum) (total square z.spectrum)
    (total oddP z.spectrum) (total big z.spectrum)
  have bound : out.length ≤ 1 := decode_length _ _ _ _ _
  change _ ↔ out.length = 1
  constructor
  · intro optimal
    obtain ⟨y,t⟩ := project_shape a.split.counts z.shape
    obtain ⟨hs,hp,hc⟩ := (physical_iff z y t).mp optimal
    have mem : y.s ∈ out := decoded.mpr ⟨hs, t.pair, t.quad, hp, hc⟩
    have pos := List.length_pos_of_mem mem
    omega
  · intro size
    have pos : 0 < out.length := by omega
    obtain ⟨s,hs⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨l,k,h,u,v⟩ := decoded.mp hs
    obtain ⟨y,rfl,hy⟩ := ((mem_catalogue _ _).mp l).attain
    obtain ⟨_,yu,yv⟩ := (record_iff y).mp hy
    have t : Stats y z.spectrum := ⟨k,h,u.trans yu.symm,v.trans yv.symm⟩
    exact (physical_iff z y t).mpr ⟨l,u,v⟩

/-- On the terminal-imbalance plateau every bridge direction is forced
    by the minimum mismatch condition. -/
theorem forced_direction {a b m d : Int} (hm : 0 < m)
    (cap : m ≤ max 0 (max (min a b) (min (-a) (-b))))
    (lo : -m ≤ d) (hi : d ≤ m) (best : mismatch a b d = q2 a b m) :
    (m ≤ min a b ∧ d = m) ∨ (m ≤ min (-a) (-b) ∧ d = -m) := by
  unfold mismatch q2 mag at best
  omega

theorem wide_direction (x : Cut) (hc : x.c = x.connected)
    (t d : Int) (ht : 0 < t) (hw : t ≤ x.width)
    (flow : Feasible (x.m+2*t) x.nR x.nB d)
    (best : mismatch x.a x.b d = q2 x.a x.b (x.m+2*t)) :
    (x.m+2*t ≤ min x.a x.b ∧ d = x.m+2*t) ∨
      (x.m+2*t ≤ min (-x.a) (-x.b) ∧ d = -(x.m+2*t)) := by
  have hn := x.m0
  have b := x.width_info.2.2
  unfold Cut.slack pos at b
  have cap : x.m+2*t ≤ x.threshold := by omega
  exact forced_direction (by omega) cap flow.lo flow.hi best

theorem fixed_functions {p : Problem} (a : Analysis p) {σ τ}
    (f : Functions p σ τ) :
    ∃ (z : Presented a) (y : Completion a.cut),
      z.cs = links p σ τ ∧ Stats y z.spectrum ∧
      (Minimum (Reaches (full p.f p.g (links p σ τ))) id a.cut.value ↔
        y.s ∈ catalogue a.cut ∧
        total oddP z.spectrum = q a.cut.a a.cut.b (y.s.M a.cut) ∧
        total big z.spectrum = y.s.C a.cut) := by
  obtain ⟨z, hz⟩ := a.present ((functions_iff p σ τ).mp f)
  obtain ⟨y, t⟩ := project_shape a.split.counts z.shape
  exact ⟨z, y, hz, t, by rw [← hz]; exact physical_iff z y t⟩

/-- Every entry of this duplicate-free list has a real witness. -/
theorem catalogue_physical {p : Problem} (a : Analysis p) (s : Short) :
    s ∈ catalogue a.cut ↔
      ∃ σ τ, ∃ y : Completion a.cut, Functions p σ τ ∧ y.s = s ∧
        y.cost = a.cut.value ∧ Implements a (links p σ τ) y ∧
        Minimum (Reaches (full p.f p.g (links p σ τ))) id a.cut.value := by
  rw [mem_catalogue]
  exact a.physical_layers s
end Bicolor.PaperI
