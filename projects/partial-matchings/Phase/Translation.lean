import Phase.Spectrum
import LayerTest

/-! The supported sets are sets of pairs of actual functions. The two
cycle counts identify their old layer without reclassifying a physical
square after a pin. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (Problem Analysis Edge full Bij ends bonds countNames holes
  holes_row hole_perm holes_app bonds_app row_add row_zero)

open Raw (Functions links Reaches functions_iff fours tiny)

variable {p : Problem} {w : Locked p} (a : Data w) (u : Analysis p)
  {σ τ : Nat → Nat} {s t : Short} {b z : State}

noncomputable def pairedGraph (p : Problem) (σ τ) := full p.f p.g (links p σ τ)
def correct (p : Problem) (σ τ) (v : Int) := Minimum (Reaches (pairedGraph p σ τ)) id v

def Data.member (s : Short) (σ τ) := w.respects σ τ ∧
  ∃ z, Shape a.tiles z ∧ Parts (pairedGraph p σ τ) (a.frozen++z) ∧ a.hits z s

def Original (u : Analysis p) (t : Short) (σ τ) :=
  ∃ z : Raw.Presented u,z.cs=links p σ τ ∧
    t ∈ PaperI.decode u.cut (total tiny z.spectrum) (total square z.spectrum)
      (total oddP z.spectrum) (total big z.spectrum)

def shift (a : Data w) (b : State) (s t : Short) :=
  t.k=s.k+total tiny a.frozen-total tiny b+s1 a.tiles ∧
    fours t=fours s+total square a.frozen-total square b+s3 a.tiles

theorem Data.member_ok (h : a.member s σ τ) : Listed a.stock s ∧ correct p σ τ a.value := by
  obtain ⟨r,z,g,f,u⟩ := h
  have k := (a.recognize g).2.mpr ⟨s,u⟩
  exact ⟨u.1,k ▸ f.price.exact (((functions_iff _ _ _).mp r.1).simple p.distinct)⟩

theorem Data.decision (r : w.respects σ τ) :
    correct p σ τ a.value ↔ ∃ s,a.member s σ τ := by
  constructor
  · intro q
    obtain ⟨z,m,f,k⟩ := a.pair r
    obtain ⟨s,y⟩ := k.mp q
    exact ⟨s,r,z,m,f,y⟩
  · rintro ⟨_,h⟩;exact (a.member_ok h).2

theorem Data.four (r : w.respects σ τ) (g : Parts (pairedGraph p σ τ) z) :
    correct p σ τ a.value ↔
      ∃ s,Listed a.stock s ∧ report z=report a.frozen+a.readout s := by
  obtain ⟨z',t,f,k⟩ := a.pair r
  have e := Spectrum.readings g f (((functions_iff _ _ _).mp r.1).simple p.distinct)
  rw [e,report_append,correct,pairedGraph,k]
  constructor
  · rintro ⟨s,l,v⟩
    exact ⟨s,l,by rw [v]⟩
  · rintro ⟨s,l,v⟩
    refine ⟨s,l,?_⟩
    have cancel (x y z : Score) (h : x+y=x+z) : y=z := by
      have k := congrArg Score.k h
      have q := congrArg Score.v h
      have u := congrArg Score.u h
      have l := congrArg Score.l h
      simp only [Score.add_k,Score.add_v,Score.add_u,Score.add_l] at k q u l
      apply Score.ext <;> omega
    exact cancel _ _ _ v

theorem Data.one_layer (h : a.member s σ τ) (k : a.member t σ τ) : s=t := by
  obtain ⟨r,z,_,f,v⟩ := h
  obtain ⟨_,z',_,g,n⟩ := k
  have e := Spectrum.readings f g (((functions_iff _ _ _).mp r.1).simple p.distinct)
  rw [report_append,report_append,v.2,n.2] at e
  have h1 := congrArg Score.k e
  have h2 := congrArg Score.v e
  simp only [readout,answer,Book.result,namedShort,Score.short,Score.rest,
    Score.add_k,Score.add_v] at h1 h2
  exact v.1.unique n.1 (by omega) (by omega)

theorem Data.nonempty : Listed a.stock s ↔ ∃ σ τ,a.member s σ τ := by
  constructor
  · intro m
    obtain ⟨σ,τ,z,r,t,g,v,_⟩ := a.physical _ m
    exact ⟨_,_,r,z,t,v,m,g⟩
  · rintro ⟨_,_,h⟩;exact (a.member_ok h).1

theorem global_test (f : Functions p σ τ) :
    correct p σ τ u.cut.value ↔ ∃ t, Original u t σ τ := by
  constructor
  · intro k
    obtain ⟨z,e⟩ := u.present ((functions_iff p σ τ).mp f)
    have h := (PaperI.four_counts_iff z).mp (by rw [e];exact k)
    obtain ⟨t,m⟩ := List.exists_mem_of_length_pos (by rw [h];decide : 0 < _)
    exact ⟨_,z,e,m⟩
  · rintro ⟨t,z,e,h⟩
    unfold correct pairedGraph
    rw [←e,PaperI.four_counts_iff]
    have v := List.length_pos_of_mem h
    have g := PaperI.decode_length u.cut (total tiny z.spectrum) (total square z.spectrum)
      (total oddP z.spectrum) (total big z.spectrum)
    omega

theorem Original.listed (h : Original u t σ τ) : Layer u.cut t := by
  obtain ⟨z,e,k⟩ := h
  exact (PaperI.mem_catalogue _ _).mp (PaperI.decoded.mp k).1

theorem translated (f : Parts u.fixed b)
    (h : a.member s σ τ) (m : Original u t σ τ) : shift a b s t := by
  obtain ⟨r,z,_,g,v⟩ := h
  obtain ⟨z',e,k⟩ := m
  have q := u.after f z'
  rw [e] at q
  have i := Spectrum.readings g q (((functions_iff _ _ _).mp r.1).simple p.distinct)
  rw [report_append,report_append,v.2] at i
  obtain ⟨_,j,d,_⟩ := PaperI.decoded.mp k
  have h1 := congrArg Score.k i
  have h2 := congrArg Score.v i
  simp only [Data.readout,answer,direct,Book.result,namedShort,Score.short,Score.rest,
    Score.add_k,Score.add_v,report] at h1 h2
  unfold shift;omega

theorem Data.monotone : u.cut.value≤a.value := by
  obtain ⟨i,⟨cs,h,r⟩,e⟩ := a.minimum.2
  rw [←e]
  exact (Raw.raw_exact u).1 i ⟨_,(w.extend _).mp h,r⟩

theorem Data.retains (r : w.respects σ τ) :
    correct p σ τ u.cut.value ↔ a.value=u.cut.value ∧ correct p σ τ a.value := by
  constructor
  · intro q
    obtain ⟨i,j,k⟩ := q.2
    have l := a.functions.1 i ⟨_,_,r,j⟩
    have e : a.value=u.cut.value := Int.le_antisymm (k ▸ l) (a.monotone u)
    exact ⟨e,by rw [e];exact q⟩
  · rintro ⟨h,g⟩;rw [←h];exact g

theorem Data.translate (f : Parts u.fixed b) (e : a.value=u.cut.value)
    (m : Listed a.stock s) :
    ∃ t,Layer u.cut t ∧ shift a b s t ∧
      (∀ y,Layer u.cut y → shift a b s y → y=t) ∧
      (∀ σ τ,a.member s σ τ → Original u t σ τ) := by
  have find {σ τ} (h : a.member s σ τ) :
      ∃ t,Original u t σ τ ∧ Layer u.cut t ∧ shift a b s t := by
    have q := (a.retains u h.1).mpr ⟨e,(a.member_ok h).2⟩
    obtain ⟨t,v⟩ := (global_test u h.1.1).mp q
    exact ⟨t,v,Original.listed u v,translated a u f h v⟩
  obtain ⟨σ,τ,h⟩ := a.nonempty.mp m
  obtain ⟨t,_,g,k⟩ := find h
  have unique (y) (r : Layer u.cut y) (z : shift a b s y) : y=t :=
    PaperI.layer_unique r g (z.1.trans k.1.symm) (z.2.trans k.2.symm)
  refine ⟨_,g,k,unique,?_⟩
  intro σ τ j
  obtain ⟨y,v,r,z⟩ := find j
  rw [←unique y r z];exact v

/-- Equality of labelled sets. Price increase makes the old support empty.
In the other case the original and conditional signatures differ by a
fixed translation. No multiplicity for scripts or edge-list orders. -/
theorem Data.support (f : Parts u.fixed b) (t : Short) (σ τ) :
    (w.respects σ τ ∧ Original u t σ τ) ↔
      a.value=u.cut.value ∧ Layer u.cut t ∧
        ∃ s, a.member s σ τ ∧ shift a b s t := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨e,q⟩ := (a.retains u h).mp ((global_test u h.1).mpr ⟨_,m⟩)
    obtain ⟨s,r⟩ := (a.decision h).mp q
    exact ⟨e,Original.listed u m,s,r,translated a u f r m⟩
  · rintro ⟨e,l,s,r,k⟩
    obtain ⟨y,_,_,unique,all⟩ := a.translate u f e (a.member_ok r).1
    exact ⟨r.1,by rw [unique t l k];exact all σ τ r⟩

theorem Data.injective {s' : Short} (m : Listed a.stock s) (n : Listed a.stock s')
    (h : shift a b s t) (k : shift a b s' t) : s=s' := by
  unfold shift at h k
  exact m.unique n (by omega) (by omega)
end Bicolor.Phase
