import Phase.Translation

/-! The support after pinning cannot skip a regular layer. -/
namespace Bicolor.Phase
open Routing Raw Edits
set_option maxHeartbeats 1800000
variable {p : Problem} {w : Locked p} (a : Data w) (u : Analysis p) {b : State}

def supported (w : Locked p) (u : Analysis p) (s : Short) :=
  ∃ σ τ,w.respects σ τ ∧ Original u s σ τ
def Data.offset2 (b : State) := total tiny a.frozen-total tiny b+s1 a.tiles
def Data.offset4 (b : State) := total square a.frozen-total square b+s3 a.tiles
def Data.indexStart (u : Analysis p) (b : State) :=
  fours (u.cut.regular 0)-fours (a.stock.regular 0)-a.offset4 b

theorem Data.has_support (f : Parts u.fixed b) (s : Short) :
    supported w u s ↔ a.value=u.cut.value ∧ Layer u.cut s ∧ ∃ t,Listed a.stock t ∧ shift a b t s := by
  constructor
  · rintro ⟨σ,τ,r,z⟩
    obtain ⟨e,h,t,m,k⟩ := (a.support u f s σ τ).mp ⟨r,z⟩
    exact ⟨e,h,t,(a.member_ok m).1,k⟩
  · rintro ⟨e,h,t,l,k⟩
    obtain ⟨σ,τ,m⟩ := a.nonempty.mp l
    exact ⟨_,_,(a.support u f s σ τ).mpr ⟨e,h,t,m,k⟩⟩

theorem Data.top (f : Parts u.fixed b) (e : a.value=u.cut.value) :
    a.stock.k+a.offset2 b=u.cut.k ∨
    (u.cut.Twin ∧ a.stock.k+a.offset2 b=u.cut.k-1) := by
  have l : Listed a.stock (a.stock.regular 0) := .inl ⟨_,by decide,a.stock.width_info.1,rfl⟩
  obtain ⟨s,g,v,_⟩ := a.translate u f e l
  have k := v.1
  unfold offset2
  rcases g with ⟨i,_,_,rfl⟩|⟨h,rfl⟩
  · left;simp only [Book.regular,Cut.regular] at k;omega
  · right;refine ⟨h,?_⟩;simp only [Book.regular,Cut.alternate] at k;omega

theorem regular_index (x : Cut) (i : Int) :
    Layer x (x.regular i) ↔ 0≤i ∧ i≤x.width := by
  constructor
  · rintro (⟨j,z,t,h⟩|⟨_,h⟩)
    · have e := Bicolor.regular_injective h;omega
    · exact False.elim (Bicolor.regular_ne_alternate _ _ h)
  · rintro ⟨z,t⟩;exact .inl ⟨_,z,t,rfl⟩

theorem Data.shift_regular (b : State) (i j : Int) :
    shift a b (a.stock.regular j) (u.cut.regular i) ↔
    a.stock.k+a.offset2 b=u.cut.k ∧ j=i-a.indexStart u b := by
  simp only [shift,offset2,indexStart,offset4,fours,Book.regular,Cut.regular,Short.h,Short.j]
  omega

theorem Data.interval (f : Parts u.fixed b) (i : Int) :
    supported w u (u.cut.regular i) ↔
      a.value=u.cut.value ∧ a.stock.k+a.offset2 b=u.cut.k ∧
      0≤i ∧ i≤u.cut.width ∧ a.indexStart u b≤i ∧ i≤a.indexStart u b+a.stock.width := by
  rw [a.has_support u f,regular_index]
  constructor
  · rintro ⟨e,⟨z,t⟩,s,l,m⟩
    rcases l with ⟨j,x,y,rfl⟩|⟨_,rfl⟩
    · obtain ⟨k,r⟩ := (a.shift_regular u b i j).mp m
      exact ⟨e,k,z,t,by omega,by omega⟩
    · have h := a.top u f e
      have k := m.1
      simp only [Book.alternate,Cut.regular] at k
      unfold offset2 at h;omega
  · rintro ⟨e,k,z,t,x,y⟩
    let j := i-a.indexStart u b
    exact ⟨e,⟨z,t⟩,_,.inl ⟨j,by unfold j;omega,by unfold j;omega,rfl⟩,
      (a.shift_regular u b i j).mpr ⟨k,rfl⟩⟩

include a in
theorem Data.no_holes (f : Parts u.fixed b) {i j t : Int} (lo : i≤t) (hi : t≤j)
    (s : supported w u (u.cut.regular i)) (z : supported w u (u.cut.regular j)) :
    supported w u (u.cut.regular t) := by
  rw [a.interval u f] at s z ⊢
  exact ⟨s.1,s.2.1,by omega,by omega,by omega,by omega⟩

theorem Data.twin_retained (f : Parts u.fixed b) (e : a.value=u.cut.value)
    (v : a.stock.Twin) : u.cut.Twin ∧ a.stock.k+a.offset2 b=u.cut.k ∧
    supported w u (u.cut.regular 0) ∧ supported w u u.cut.alternate := by
  have z : Listed a.stock (a.stock.regular 0) := .inl ⟨_,by decide,a.stock.width_info.1,rfl⟩
  have r : Listed a.stock a.stock.alternate := .inr ⟨v,rfl⟩
  obtain ⟨s,h,m,_⟩ := a.translate u f e z
  obtain ⟨t,l,n,_⟩ := a.translate u f e r
  have k := m.1
  have j := n.1
  have y : supported w u s := (a.has_support u f s).mpr ⟨e,h,_,z,m⟩
  have x : supported w u t := (a.has_support u f t).mpr ⟨e,l,_,r,n⟩
  rcases h with ⟨i,u₀,u₁,rfl⟩|⟨_,rfl⟩ <;>
    rcases l with ⟨o,_,_,rfl⟩|⟨v',rfl⟩ <;>
    simp only [Cut.regular,Cut.alternate,Book.regular,Book.alternate] at k j
  · omega
  · have := Bicolor.twin_width v'
    have a₁ : i=0 := by omega
    refine ⟨v',by unfold offset2;omega,?_,x⟩
    rw [←a₁];exact y
  · omega
  · omega

end Bicolor.Phase
