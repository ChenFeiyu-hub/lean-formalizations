import Phase.AvoidOne

/-! An arbitrary fixed table predicate, counted below every reachable prefix. The next-partner sum also holds for a specified original layer. -/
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

variable {V : (Nat → Nat) → (Nat → Nat) → Prop}
  {K : Locked m → Prop} {Y : Locked m → Int} {x₀ : S} {L : List Edge}
  {j₀ k₀ n₀ : Int}

def family (V : (Nat → Nat) → (Nat → Nat) → Prop) (w : Locked m) (es : List Edge) :=
  ∃ σ τ,w.respects σ τ ∧ V σ τ ∧ es=links m σ τ

structure Counts (K : Locked m → Prop) (V : (Nat → Nat) → (Nat → Nat) → Prop)
    (Y : Locked m → Int) : Prop where
  step : ∀ w,K w → ∀ e,free w e → K (child w e)
  counts : ∀ w,K w → Count (family V w) (Y w)

theorem family_child (g : free w e) :
    family V (child w e) es ↔ family V w es ∧ e∈es := by
  constructor
  · rintro ⟨σ,τ,k,h,rfl⟩
    obtain ⟨a,b⟩ := (child_iff g).mp k
    exact ⟨⟨_,_,a,h,rfl⟩,b⟩
  · rintro ⟨⟨σ,τ,k,h,rfl⟩,b⟩
    exact ⟨_,_,(child_iff g).mpr ⟨k,b⟩,h,rfl⟩

theorem family_one (x : x₀∈w.left) (a : e∈options w x₀) {d : Edge}
    (b : d∈options w x₀) (r : family V (child w e) es)
    (s : family V (child w d) es) : e=d := by
  obtain ⟨⟨σ,τ,h,_,rfl⟩,v⟩ := (family_child (option_free x a)).mp r
  exact row_unique h.1 a b v ((family_child (option_free x b)).mp s).2

theorem Counts.nonneg (g : Counts K V Y) (h : K w) : 0≤Y w := by
  obtain ⟨l,_,a⟩ := g.counts w h
  omega

theorem Counts.sum (g : Counts K V Y) (h : K w) (x : x₀∈w.left) :
    total (fun e => Y (child w e)) (options w x₀)=Y w := by
  obtain ⟨T,i,j⟩ := Count.rows (options w x₀) (options_nd w x₀)
    (fun e => family V (child w e)) (fun e => Y (child w e))
    (fun e v => g.counts _ (g.step _ h _ (option_free x v)))
  rw [←j]
  refine Count.unique ?_ (g.counts w h)
  apply Count.transport T i.distinct (fun z t => z.2=t)
  · exact fun _ _ => ⟨_,rfl⟩
  · intro es
    constructor
    · rintro ⟨σ,τ,r,b,rfl⟩
      obtain ⟨e,p,s⟩ := row_covers x r
      exact ⟨(e,_),(i.covers _).mpr ⟨p,(family_child (option_free x p)).mpr
        ⟨⟨_,_,r,b,rfl⟩,s⟩⟩,rfl⟩
    · rintro ⟨⟨e,ys⟩,y,rfl⟩
      obtain ⟨p,r⟩ := (i.covers _).mp y
      exact ((family_child (option_free x p)).mp r).1
  · rintro ⟨e,y⟩ p ⟨d,y'⟩ b z r s
    change y=z at r
    change y'=z at s
    subst y y'
    obtain ⟨a,t⟩ := (i.covers _).mp p
    obtain ⟨u,k⟩ := (i.covers _).mp b
    exact Prod.ext (family_one x a u t k) rfl
  · exact fun _ _ _ _ h k => h.symm.trans k

theorem final_table (n : w.left=[]) (r : w.respects σ τ) :
    (links m σ τ).Perm w.pre := by
  obtain ⟨f,z,d⟩ := r
  have k := (Raw.functions_iff _ _ _).mp f
  have v := (w.extend _).mpr ⟨(d.map _).symm.trans k.1,(d.map _).symm.trans k.2⟩
  have a := v.1
  rw [n] at a
  have b := List.map_eq_nil_iff.mp a.eq_nil
  rwa [b,List.append_nil] at d

theorem family_unique (n : w.left=[]) (s : family V w es) (t : family V w ds) : es=ds := by
  obtain ⟨_,_,v,_,rfl⟩ := s
  obtain ⟨_,_,r,_,rfl⟩ := t
  exact canonical ((final_table n v).trans (final_table n r).symm)

theorem Counts.one (g : Counts K V Y) (h : K w) (n : w.left=[]) (s : family V w es) :
    Y w=1 := by
  apply (g.counts w h).unique
  refine ⟨[es],⟨by simp,?_⟩,rfl⟩
  intro ds
  rw [List.mem_singleton]
  exact ⟨fun t => t.symm ▸ s,fun t => family_unique n t s⟩

theorem shorter (g : free w e) :
    (child w e).left.length < w.left.length := by
  unfold child
  rw [dif_pos g]
  change (w.left.erase (e.atSide true)).length < w.left.length
  rw [List.length_erase_of_mem g.1]
  have := List.length_pos_of_mem g.1
  omega

end
end Bicolor.Phase.Original
