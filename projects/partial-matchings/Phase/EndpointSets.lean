import Phase.Uniqueness

/-! Canonical finite tables of the original functions. The association below is total and one-to-one in both directions, with the same four readings on the same graph. -/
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

def tables (A : Data w) (h : Short) (xs : List Edge) :=
  ∃ σ τ, A.member h σ τ ∧ xs=links m σ τ

def corresponds (F : Frame A) (h : Short) (p : Contact) (xs : List Edge) :=
  tables A h xs ∧ ∃ es,w.fills es ∧ xs.Perm (w.pre++es) ∧ uses F.f p es

theorem readings {x y : Edits.State}
    (v : w.respects σ τ) (g : Parts (pairedGraph m σ τ) (A.frozen++x))
    (k : (links m σ τ).Perm (w.pre++es)) (r : Parts (full m.f m.g (w.pre++es)) (A.frozen++y)) :
    report x=report y := by
  rw [←Raw.full_perm _ _ k] at r
  have d := Spectrum.readings g r (((Raw.functions_iff _ _ _).mp v.1).simple m.distinct)
  rw [report_append,report_append] at d
  apply Score.ext
  · exact Int.add_left_cancel (congrArg Score.k d)
  · exact Int.add_left_cancel (congrArg Score.v d)
  · exact Int.add_left_cancel (congrArg Score.u d)
  · exact Int.add_left_cancel (congrArg Score.l d)

theorem from_contacts {F : Frame A} (o : Listed A.stock h)
    (j : paid (kind F.f) F.ids (A.readout h) p) :
    ∃xs,corresponds F h p xs := by
  obtain ⟨es,z,v,y,k,b⟩ := filled F j
  obtain ⟨σ,τ,g,e⟩ := Raw.Bij.functions (p:=m) ((w.extend _).mp v)
  have q : w.respects σ τ := ⟨g,es,e⟩
  obtain ⟨x,n,r,_⟩ := A.pair q
  have d := readings (A:=A) q r e k
  exact ⟨links m σ τ,⟨σ,τ,⟨q,x,n,r,o,d.trans b⟩,rfl⟩,es,v,e,y⟩

theorem to_contacts (F : Frame A) (v : tables A h es) :
    ∃p,paid (kind F.f) F.ids (A.readout h) p ∧ corresponds F h p es := by
  have t := v
  obtain ⟨σ,τ,⟨g,x,_,b,_,c⟩,rfl⟩ := v
  obtain ⟨ds,d⟩ := g.2
  have u := (Raw.functions_iff _ _ _).mp g.1
  have a : w.fills ds := by
    apply (w.extend _).mpr
    exact ⟨(d.map _).symm.trans u.1,(d.map _).symm.trans u.2⟩
  have y := F.pull_fit a
  have r := F.pull_uses a
  obtain ⟨v,s⟩ := y.scheme
  obtain ⟨qs,z,j,o,k,e⟩ := filled F (u:=v) (p:=F.pull ds) ⟨y,s⟩
  have q := filled_unique (F:=F) y a r j o
  have x := readings (A:=A) g b (d.trans (q.append_left w.pre)) k
  have h : v=A.readout h := e.symm.trans (x.symm.trans c)
  exact ⟨_,⟨y,h ▸ s⟩,t,ds,a,d,r⟩

theorem associates {F : Frame A} (n : Fit (kind F.f) F.ids p) (g : Fit (kind F.f) F.ids q)
    (x : corresponds F h p es) (y : corresponds F h q es) : p=q := by
  obtain ⟨_,a,v,k,i⟩ := x
  obtain ⟨_,b,w,e,j⟩ := y
  have h := (List.perm_append_left_iff _).mp (k.symm.trans e)
  exact (read_back v n i).symm.trans (read_back v g (fun _ m => j _ (h.mem_iff.mp m)))

theorem one_table {F : Frame A} (n : Fit (kind F.f) F.ids p)
    (x : corresponds F h p es) (y : corresponds F h p ds) : es=ds := by
  obtain ⟨⟨σ,τ,_,rfl⟩,a,v,k,i⟩ := x
  obtain ⟨⟨σ',τ',_,rfl⟩,b,w,e,j⟩ := y
  exact canonical (k.trans (((filled_unique n v i w j).append_left _).trans e.symm))

theorem transport (F : Frame A) (o : Listed A.stock h) {N : Int}
    (c : Count (paid (kind F.f) F.ids (A.readout h)) N) : Count (tables A h) N := by
  obtain ⟨l,v,rfl⟩ := c
  apply Count.transport l v.distinct (corresponds F h)
  · exact fun _ u => from_contacts o ((v.covers _).mp u)
  · intro y
    constructor
    · intro d
      obtain ⟨p,g,t⟩ := to_contacts F d
      exact ⟨_,(v.covers _).mpr g,t⟩
    · exact fun ⟨_,_,e⟩ => e.1
  · exact fun _ i _ j _ => associates ((v.covers _).mp i).1 ((v.covers _).mp j).1
  · exact fun _ i _ _ => one_table ((v.covers _).mp i).1

end
end Bicolor.Phase.Original
