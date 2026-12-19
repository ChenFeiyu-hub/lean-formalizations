import Phase.Ledger

/-! Remove one actually marked pair, or insert it. This is reversible on contacts and subtracts one occurrence of exactly its own type. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

theorem short_cons : shortList (h::cs)=shortList [h]+shortList cs := short_append [h] cs

theorem freq_step (g : l.Perm ([x,y]++r)) (d : stamp t h x y i) (m : h≠four)
    (w : Fit t l p) (e : tied p x y i) (a : k₀≠four) :
    freq t p k₀ l=[h].count k₀+freq t (cut p r) k₀ r := by
  rw [freq_perm g,freq_join,←freq_cut (l:=[x,y]),(tied.contains w e).2,freq_pair d m a,freq_cut]

theorem peel (g : l.Perm ([x,y]++r)) (d : stamp t h x y i) (m : h≠four)
    (b : ledgerOK t l (h::cs) q₀ c₀ p) (e : tied p x y i) :
    ledgerOK t r cs q₀ c₀ (cut p r) ∧ join (smallPair x y i) (cut p r)=p := by
  obtain ⟨w,o,n⟩ := b
  obtain ⟨a,f⟩ := tied.contains w e
  have w₁ := w.perm g
  obtain ⟨z,k,v⟩ := w₁.split a
  obtain ⟨u,j,A,B,R⟩ := (o.perm g).divide w₁ a
  have D : tied (cut p [x,y]) x y i := fun b => ⟨.head _,e b⟩
  have s := A.two_price z d D m (.refl _)
  have J : j=shortList cs+Score.rest q₀ c₀ := by
    rw [short_cons,s] at R
    have a := congrArg Score.k R
    have b := congrArg Score.v R
    have c := congrArg Score.u R
    have d := congrArg Score.l R
    apply Score.ext <;> simp only [Score.add_k,Score.add_v,Score.add_u,Score.add_l] at * <;> omega
  rw [J] at B
  refine ⟨⟨k,B,?_⟩,by rwa [←f]⟩
  intro k₀ a
  have c := n k₀ a
  rw [freq_step g d m w e a,List.count_singleton,List.count_cons] at c
  omega

theorem insert (g : l.Perm ([x,y]++r)) (n : l.Nodup) (d : stamp t h x y i) (m : h≠four)
    (b : ledgerOK t r cs q₀ c₀ p) :
    ledgerOK t l (h::cs) q₀ c₀ (join (smallPair x y i) p) ∧
    tied (join (smallPair x y i) p) x y i ∧ cut (join (smallPair x y i) p) r=p := by
  obtain ⟨w,v,f⟩ := b
  have r₁ := g.nodup n
  have k := (d.fit.union w r₁).perm g.symm
  have e : tied (join (smallPair x y i) p) x y i := fun a => .inl (pair_tied x y i a)
  have z := combine_right d.fit w r₁
  refine ⟨⟨k,?_,?_⟩,e,z⟩
  · have a : small (smallPair x y i) (join (smallPair x y i) p) [x,y] := fun _ _ _ h => .inl h
    have u : small p (join (smallPair x y i) p) r := fun _ _ _ h => .inr h
    have c := (((d.scheme m).mono a).add (v.mono u)).perm g.symm
    rw [short_cons,show ∀a b c : Score,(a+b)+c=a+(b+c) by intro a b c; apply Score.ext <;> simp [Int.add_assoc]]
    exact c
  · intro k₀ a
    rw [freq_step g d m k e a,z,f k₀ a,List.count_singleton,List.count_cons,Nat.add_comm]

end Bicolor.Phase.Labels
