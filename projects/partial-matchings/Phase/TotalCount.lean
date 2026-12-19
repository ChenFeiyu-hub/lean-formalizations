import Phase.SupportCount

/-! Adding the counts of all optimal layers, without repetition of a labelled table, directly over the endpoint input. -/
namespace Bicolor.Phase.Original
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Labels
open Raw (S G D P Edge U E Parts ends bonds holes agrees tag solid post ga gc d0 da zd dp db sym holes_app holes_row bonds_app Problem links Bij full)
noncomputable section

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
  {f : Nat → Piece} {m : Problem} {w : Locked m} {A : Data w} {e : Edge}
  {es ds : List Edge} {σ τ : Nat → Nat} {h : Short}

def whole (A : Data w) (xs : List Edge) :=
  ∃ σ τ, w.respects σ τ ∧ xs=links m σ τ ∧
    Minimum (Raw.Reaches (full m.f m.g xs)) id A.value

theorem whole_iff (A : Data w) (xs : List Edge) :
    whole A xs ↔ ∃ h,Listed A.stock h ∧ optimum A h xs := by
  constructor
  · rintro ⟨σ,τ,v,rfl,f⟩
    obtain ⟨h,g⟩ := (A.decision v).mp f
    have o := (A.member_ok g).1
    exact ⟨h,o,(optimum_iff o).mp ⟨σ,τ,g,rfl⟩⟩
  · rintro ⟨_,_,σ,τ,r,e,k,_⟩
    exact ⟨σ,τ,r,e,k⟩

theorem disjoint {j : Short} (o : Listed A.stock h) (d : Listed A.stock j)
    (r : optimum A h es) (s : optimum A j es) : h=j := by
  obtain ⟨σ,τ,v,rfl,_,z,f,g⟩ := r
  obtain ⟨_,_,_,_,_,z',f',g'⟩ := s
  have eq := Spectrum.readings f f' (((Raw.functions_iff _ _ _).mp v.1).simple m.distinct)
  rw [g,g'] at eq
  apply Listed.unique o d
  · have y := congrArg Score.k eq
    simp only [Score.add_k,Data.readout,answer,Book.result,namedShort,Score.short,Score.rest] at y
    omega
  · have y := congrArg Score.v eq
    simp only [Score.add_v,Data.readout,answer,Book.result,namedShort,Score.short,Score.rest] at y
    omega

def strip (x : Book) := (List.range (x.width.toNat+1)).map fun (k : Nat) => x.regular (k:Int)
open Classical in
def layers (x : Book) := if x.Twin then x.alternate::strip x else strip x

theorem layer_list (x : Book) : Exact (layers x) (Listed x) := by
  have f := x.width_info.1
  have nz : (strip x).Nodup := by
    unfold strip List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro a b c e
    have d := congrArg Short.f2 e
    have g := congrArg Short.g2 e
    simp only [Book.regular] at d g
    exact c (by omega)
  have mem : ∀ u,u ∈ strip x ↔ ∃ i,0≤i ∧ i≤x.width ∧ u=x.regular i := by
    intro u
    simp only [strip,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨k,h,e⟩
      exact ⟨k,by omega,by omega,e.symm⟩
    · rintro ⟨i,a,b,rfl⟩
      exact ⟨i.toNat,by omega,by rw [Int.toNat_of_nonneg a]⟩
  have exc : x.alternate ∉ strip x := by
    intro g
    obtain ⟨i,_,_,e⟩ := (mem _).mp g
    have d := congrArg Short.k e
    simp only [Book.regular,Book.alternate] at d
    omega
  by_cases k : x.Twin
  · rw [layers,if_pos k]
    exact ⟨List.nodup_cons.mpr ⟨exc,nz⟩,fun u => by
      rw [List.mem_cons,mem]
      simp only [Listed,k,true_and,or_comm]⟩
  · rw [layers,if_neg k]
    exact ⟨nz,fun u => by rw [mem];simp only [Listed,k,false_and,or_false]⟩

theorem sum_exact (A : Data w) {L : List Short} (p : Exact L (Listed A.stock)) :
    Count (whole A) (total (size A) L) := by
  obtain ⟨D,i,j⟩ := Count.rows L p.distinct (optimum A) (size A)
    (fun h g => counted A ((p.covers h).mp g))
  rw [← j]
  apply Count.transport D i.distinct (fun x y => x.2=y)
  · exact fun _ _ => ⟨_,rfl⟩
  · intro y
    rw [whole_iff]
    constructor
    · rintro ⟨h,o,k⟩
      exact ⟨(h,y),(i.covers _).mpr ⟨(p.covers _).mpr o,k⟩,rfl⟩
    · rintro ⟨⟨h,z⟩,g,rfl⟩
      obtain ⟨o,k⟩ := (i.covers _).mp g
      exact ⟨h,(p.covers _).mp o,k⟩
  · rintro ⟨h,x⟩ g ⟨u,y⟩ l z r s
    change x=z at r
    change y=z at s
    subst x y
    obtain ⟨o,k⟩ := (i.covers _).mp g
    obtain ⟨v,t⟩ := (i.covers _).mp l
    have a := disjoint ((p.covers _).mp o) ((p.covers _).mp v) k t
    exact Prod.ext a rfl
  · exact fun _ _ _ _ h k => h.symm.trans k

/-- A single formula for all optimal endpoint tables. Each summand admits
a choice of residual inventory and two complete code lists, and the
integer quotient is exact. -/
theorem total_count (w : Locked m) :
    let A := setup w
    let L := layers A.stock
    Exact L (Listed A.stock) ∧ Count (whole A) (total (size A) L) ∧
    ∀ h, h ∈ L → 0<size A h ∧
      ∃ r v y, (clean A.tiles).Perm (takeOut h.coupons++r) ∧ indexed r v y ∧
        size A h=Selection.H A.stock h*Incidence.value (parts r).1 v*
        Incidence.value (parts r).2 y/2^((A.stock.Q h).toNat+(A.stock.C h).toNat) := by
  intro A L
  have e := layer_list A.stock
  refine ⟨e,sum_exact A e,?_⟩
  intro h g
  have o := (e.covers h).mp g
  obtain ⟨r,k,_⟩ := layer_count A o
  obtain ⟨v,y,b⟩ := indexing r
  exact ⟨size_pos A o,r,v,y,k,b,(Int.ediv_eq_of_eq_mul_left (positive A.stock h)
    (size_formula A o k b).symm).symm⟩

/-- The output on a batch of pins. Both prices are actual minima. The
original optimum has zero surviving tables when the price increases.
Otherwise its surviving set is exactly the conditional optimum. -/
def retained (w : Locked m) (u : Raw.Analysis m) (xs : List Edge) :=
  ∃ σ τ,w.respects σ τ ∧ xs=links m σ τ ∧
    Minimum (Raw.Reaches (full m.f m.g xs)) id u.cut.value

theorem retained_iff (A : Data w) (u : Raw.Analysis m) (xs : List Edge) :
    retained w u xs ↔ A.value=u.cut.value ∧ whole A xs := by
  constructor
  · rintro ⟨σ,τ,v,rfl,p⟩
    obtain ⟨e,k⟩ := (A.retains u v).mp p
    exact ⟨e,σ,τ,v,rfl,k⟩
  · rintro ⟨e,σ,τ,v,rfl,k⟩
    exact ⟨σ,τ,v,rfl,(A.retains u v).mpr ⟨e,k⟩⟩

theorem batch (w : Locked m) (u : Raw.Analysis m) :
    let A := setup w
    let Z := total (size A) (layers A.stock)
    Minimum (Raw.ExactCost m) id u.cut.value ∧ Minimum w.accepts id A.value ∧
    u.cut.value≤A.value ∧ Count (whole A) Z ∧ 0<Z ∧
    Count (retained w u) (if A.value=u.cut.value then Z else 0) ∧
    ∃ b,Parts u.fixed b ∧ ∀ s,
      ((¬supported w u s ∧ Count (survivors w u s) 0) ∨
        (A.value=u.cut.value ∧ Layer u.cut s ∧
          ∃ h, Listed A.stock h ∧ shift A b h s ∧
            (∀ j, Listed A.stock j → shift A b j s → j=h) ∧
            Count (survivors w u s) (size A h) ∧ 0<size A h)) := by
  intro A Z
  have c : Count (whole A) Z := (total_count w).2.1
  obtain ⟨b,f,_⟩ := u.split.hidden.parts
  refine ⟨Raw.raw_exact u,A.functions,A.monotone u,c,?_,?_,b,f,support_count A u f⟩
  · have o : Listed A.stock (A.stock.regular 0) :=
      .inl ⟨_,by decide,A.stock.width_info.1,rfl⟩
    obtain ⟨es,k⟩ := occurs o
    obtain ⟨L,d,e⟩ := c
    have := List.length_pos_of_mem ((d.covers es).mpr ((whole_iff A es).mpr ⟨_,o,k⟩))
    omega
  · split
    next e => exact c.congr fun x => by simp only [retained_iff A,e,true_and]
    next e =>
      refine ⟨[],⟨by simp,?_⟩,rfl⟩
      intro x
      simp [retained_iff A,e]

end
end Bicolor.Phase.Original
