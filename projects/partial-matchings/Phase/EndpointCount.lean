import Phase.EndpointSets

/-! The per-layer formula on the finite tables of the original pair of functions, with the pinned entries retained. The counted predicates below have no reference to addresses or decomposed records. -/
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

/-- Count actual tables of the original two functions at the conditional
minimum and in a specified layer. The functions themselves are only
compared on the two finite domains, as proved in tables_iff. -/
def optimum (A : Data w) (h : Short) (xs : List Edge) :=
  ∃ σ τ, w.respects σ τ ∧ xs=links m σ τ ∧
    Minimum (Raw.Reaches (full m.f m.g xs)) id A.value ∧
    ∃ z,Parts (full m.f m.g xs) z ∧ report z=report A.frozen+A.readout h

theorem optimum_iff (o : Listed A.stock h) :
    tables A h es ↔ optimum A h es := by
  constructor
  · rintro ⟨σ,τ,v,rfl⟩
    obtain ⟨_,k⟩ := A.member_ok v
    obtain ⟨d,x,_,f,_,g⟩ := v
    exact ⟨σ,τ,d,rfl,k,_,f,by rw [report_append,g]⟩
  · rintro ⟨σ,τ,r,rfl,_,z,g,j⟩
    obtain ⟨x,f,v,_⟩ := A.pair r
    have d := Spectrum.readings v g (((Raw.functions_iff _ _ _).mp r.1).simple m.distinct)
    rw [report_append,j] at d
    have t : report x=A.readout h := by
      apply Score.ext
      · exact Int.add_left_cancel (congrArg Score.k d)
      · exact Int.add_left_cancel (congrArg Score.v d)
      · exact Int.add_left_cancel (congrArg Score.u d)
      · exact Int.add_left_cancel (congrArg Score.l d)
    exact ⟨σ,τ,⟨r,x,f,v,o,t⟩,rfl⟩

theorem positive (x : Book) (h : Short) : weights x h≠0 := by
  suffices ∀ k : Nat,(2:Int)^k≠0 from this _
  intro k
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ];exact Int.mul_ne_zero ih (by decide)

/-- Any permitted residual list and every complete direction indexing give
the same answer. The orientation factors are those of the two components
of the residual inventory, with the empty component allowed. -/
theorem labelled_count (A : Data w) (o : Listed A.stock h) {r : List Tile}
    (k : (clean A.tiles).Perm (takeOut h.coupons++r))
    {v y : Codes} (b : indexed r v y) :
    ∃ L, Exact L (optimum A h) ∧
      (L.length:Int)*weights A.stock h=
        Selection.H A.stock h*Incidence.value (parts r).1 v*Incidence.value (parts r).2 y := by
  obtain ⟨F⟩ := number A
  obtain ⟨N,z,c⟩ := all_contacts (t:=kind F.f) F.unique (List.Perm.of_eq F.inventory) o k b
  obtain ⟨L,g,d⟩ := (transport F o z).congr (fun _ => optimum_iff o)
  exact ⟨L,g,by rw [d];exact c⟩

/-- No supplied numbering, residual decomposition or encoding is needed.
Both enumerations are duplicate-free and have the same cardinality. -/
theorem raw_count (w : Locked m) (h : Short) :
    let A := setup w
    Listed A.stock h →
    ∃ r v y L C,(clean A.tiles).Perm (takeOut h.coupons++r) ∧ indexed r v y ∧
      Exact L (optimum A h) ∧ Exact C (Incidence.record A.stock h r) ∧ L.length=C.length ∧
      (L.length:Int)*2^((A.stock.Q h).toNat+(A.stock.C h).toNat)=
        Selection.H A.stock h*Incidence.value (parts r).1 v*Incidence.value (parts r).2 y := by
  intro A o
  obtain ⟨r,k,_,_,_,g⟩ := layer_count A o
  obtain ⟨v,y,b⟩ := indexing r
  obtain ⟨L,t,f⟩ := labelled_count A o k b
  obtain ⟨C,x,e⟩ := g v y b
  have j := Int.eq_of_mul_eq_mul_right (positive A.stock h) (f.trans e.symm)
  exact ⟨r,v,y,L,C,k,b,t,x,by omega,f⟩

end
end Bicolor.Phase.Original
