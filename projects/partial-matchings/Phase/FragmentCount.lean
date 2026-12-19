import Phase.Physical

/-! End-to-end residual count at the odd-path lower bound of the price
theorem. The component may have multiple tips or be a nonempty ring. -/
namespace Bicolor.Phase.Incidence
open Directed Directed.Node Routing
open Reading (Choice)
set_option maxHeartbeats 1800000

theorem sum_safe (l : List Tile) (a : Choice) (s : List Nat) :
    safe
      (delta (s.map (tiles l)) true-total (fun x => net true ((board l).pin x) (a x)) s)
      (delta (s.map (tiles l)) false-total (fun x => net false ((board l).pin x) (a x)) s)
      (bridges (s.map (tiles l)))
      ((s.map ((board l).fault a)).sum:Int) := by
  induction s with
  | nil => change safe 0 0 0 0;unfold safe;decide
  | cons i s ih =>
    let k := tiles l i
    have step := combine (single k (a i)) ih
    change safe (excess true k-net true ((board l).pin i) (a i)+_)
      (excess false k-net false ((board l).pin i) (a i)+_) _
      ((↑((board l).fault a i):Int)+_) at step
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,delta,bridges,total] at step ⊢
    have rearrange (x y u v : Int) : x+u-(y+v)=x-y+(u-v) := by omega
    rw [rearrange,rearrange]
    exact step

theorem guaranteed (l : List Tile) : (board l).lower (oddMin l).toNat := by
  intro a h
  have u := sum_safe l a (board l).ids
  rw [recover,(board l).no_net _ h true,(board l).no_net _ h false,
    Int.sub_zero,Int.sub_zero] at u
  unfold safe mag at u
  unfold oddMin Bicolor.q q2 mag Board.errors
  omega

theorem sealed_list (d : Board) (a : Choice)
    (h : ∀ i∈d.ids,∀ b,∃v,d.pin i b=some v) :
    d.q a=[] ∧ sealed (d.l a) ∧ (d.l a).map Edge.label=d.ids := by
  have t (s : List Nat) (m : ∀ i∈s,i∈d.ids) :
      s.filterMap (d.beginAt a)=[] ∧ sealed (s.filterMap (d.depart a)) ∧
      (s.filterMap (d.depart a)).map Edge.label=s := by
    induction s with
    | nil => exact ⟨rfl,by simp [sealed],rfl⟩
    | cons i s ih =>
      obtain ⟨q,v,w⟩ := ih (fun i k => m _ (.tail _ k))
      obtain ⟨x,u⟩ := h i (m _ (.head _)) (!a i)
      obtain ⟨y,z⟩ := h i (m _ (.head _)) (a i)
      rw [List.filterMap_cons_none (show d.beginAt a i=none by simp [Board.beginAt,u]),
          List.filterMap_cons_some (show d.depart a i=some ⟨i,opposite x,some y⟩ by
            simp [Board.depart,u,z])]
      refine ⟨q,?_,by rw [List.map_cons,w]⟩
      intro e k
      rcases List.mem_cons.mp k with rfl|k
      · exact ⟨y,rfl⟩
      · exact v _ k
  exact t _ fun _ k => k

theorem fixed_ring (d : Board) {i : Nat} {s : List Nat} (e : d.ids=i::s)
    (h : ∀ x∈d.ids,∀ b,∃v,d.pin x b=some v) : d.mode (some i) := by
  intro a
  obtain ⟨q,w,z⟩ := sealed_list d a h
  refine ⟨q,w,?_⟩
  cases v : d.l a with
  | nil => simp [v,e] at z
  | cons y l =>
    rw [v,List.map_cons,e] at z
    exact ⟨y,l,rfl,(List.cons.inj z).1⟩

/-- No minimum-error hypothesis remains. 'none' counts path assemblies.
For 'some i', the component has only sockets and i is the chosen first
fragment. In both cases the undirected relation has to cover all sockets,
and its minimum-error reading must satisfy the path/single-orbit test. -/
theorem component (l : List Tile) {c : Option Nat} (t : (board l).mode c)
    {b : Board.Word → Choice} (h : (board l).complete b) :
    ∃ s,Exact s ((board l).admissible c (oddMin l).toNat) ∧
      (board l).orientationSum c (oddMin l).toNat b=
        (s.length:Int)*(2:Int)^((oddMin l).toNat+Board.rings c) :=
  Board.named_count (guaranteed l) t h

theorem paths (l : List Tile) :
    ∃ b s,(board l).complete b ∧ Exact s ((board l).admissible none (oddMin l).toNat) ∧
      (board l).orientationSum none (oddMin l).toNat b=
        (s.length:Int)*(2:Int)^(oddMin l).toNat := by
  obtain ⟨b,h⟩ := Board.has_complete (board l)
  obtain ⟨s,k,w⟩ := component l (c:=none) trivial h
  exact ⟨b,s,h,k,w⟩

theorem single_tour (k : Tile) (l : List Tile)
    (p : ∀ i∈(board (k::l)).ids,∀ u,∃v,(board (k::l)).pin i u=some v) :
    ∃ b s,(board (k::l)).complete b ∧
      Exact s ((board (k::l)).admissible (some 0) (oddMin (k::l)).toNat) ∧
      (board (k::l)).orientationSum (some 0) (oddMin (k::l)).toNat b=
        (s.length:Int)*(2:Int)^((oddMin (k::l)).toNat+1) := by
  obtain ⟨b,h⟩ := Board.has_complete (board (k::l))
  have u : (board (k::l)).ids=0::List.range' 1 l.length := rfl
  obtain ⟨s,v,w⟩ := component _ (fixed_ring _ u p) h
  exact ⟨b,s,h,v,w⟩

end Bicolor.Phase.Incidence
