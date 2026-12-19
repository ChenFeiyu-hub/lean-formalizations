import Phase.OneCount

/-! From the actual four readings to the product formula on any injectively named inventory, including pinned paths crossing the cut. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

variable {d z : List Tile} {e : evenSides d} {S : Short}

theorem remove_direct (n : l.Nodup) (a : (l.map t).Perm d) (o : Listed (book d e) S)
    {N : Int} (f : ∀ r : List Nat,r.Nodup → (r.map t).Perm (clean d) →
        Count (paid t r ((book d e).result S)) N) :
    Count (paid t l (answer d e S)) N := by
  obtain ⟨x,y,h,v,u,k⟩ := force_order t l
  have k₁ := k.trans (direct_perm a)
  have m := h.nodup n
  have h₁ := f y (unique m).2.1 (by rw [u];exact clean_perm a)
  apply (direct_count m v h₁).congr
  intro p
  rw [row,k₁]
  exact ⟨fun b => paid_perm h.symm |>.mp b.1,fun b =>
    ⟨(paid_perm h).mp b,fun i g => direct_on_labels a o b i (h.mem_iff.mpr (List.mem_append_left _ g))⟩⟩

theorem all_contacts (n : l.Nodup) (a : (l.map t).Perm d) (o : Listed (book d e) S)
    (u : (clean d).Perm (takeOut S.coupons++z)) {f g : Codes} (b : indexed z f g) :
    ∃ N,Count (paid t l (answer d e S)) N ∧ N*weights (book d e) S=
      Selection.H (book d e) S*Incidence.value (parts z).1 f*Incidence.value (parts z).2 g := by
  have c := will_fit o.resources.1
  have o₁ : Listed (inspect (clean d) (still_even e)) (Raw.tally S.coupons) := by rw [c];exact o
  have h (r : List Nat) (m : r.Nodup) (v : (r.map t).Perm (clean d)) :=
    clean_aggregate (clean_ok d) o₁ u (in_order S) m v b
  rw [c] at h
  obtain ⟨x,y,w,_,v,_⟩ := force_order t l
  obtain ⟨N,_,q⟩ := h y (unique (w.nodup n)).2.1 (by rw [v];exact clean_perm a)
  refine ⟨N,remove_direct n a o ?_,q⟩
  intro r m x
  obtain ⟨M,t,r⟩ := h _ m x
  have j : weights (inspect (clean d) (still_even e)) S≠0 := by
    unfold weights
    suffices ∀ k : Nat,(2:Int)^k≠0 from this _
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ];exact Int.mul_ne_zero ih (by decide)
  have eq := Int.eq_of_mul_eq_mul_right j (r.trans q.symm)
  subst M;exact t

end Bicolor.Phase.Labels
