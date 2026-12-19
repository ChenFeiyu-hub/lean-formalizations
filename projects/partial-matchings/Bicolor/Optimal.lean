import Bicolor.Layers
namespace Bicolor
set_option maxHeartbeats 1200000

/-- One interval at the maximum common count, and at most one other vector. -/
def Layer (x : Cut) (s : Short) :=
  (∃ t : Int, 0≤t ∧ t≤x.width ∧ s=x.regular t) ∨ (x.Twin ∧ s=x.alternate)

theorem short_ext {s r : Short}
    (a : s.k=r.k) (b : s.hr=r.hr) (c : s.hb=r.hb)
    (d : s.f2=r.f2) (e : s.g2=r.g2) (f : s.p=r.p) : s=r := by
  cases s;cases r;congr

namespace Fits
variable {x : Cut} {s : Short}

theorem cap2 (p : Fits x s) : s.f2≤x.jf+s.e x ∧ s.g2≤x.jg+s.e x := by
  have u := p.delta.1
  have z := p.p0
  have m := p.wf
  have n := p.wg
  have j := p.zf
  have k := p.zg
  unfold Cut.jf Cut.jg Short.e at *
  omega

theorem regular_eq (p : Fits x s) (zero : s.e x=0)
    (hr : s.hr=x.hr) (hb : s.hb=x.hb) (hp : s.p=0) :
    0≤x.j-s.j ∧ x.j-s.j≤x.j ∧ s=x.regular (x.j-s.j) := by
  have i := x.one_side
  have e := p.cap2
  have u := p.f0
  have v := p.g0
  unfold Short.j Cut.j Short.e at *
  refine ⟨by omega,by omega,?_⟩
  apply short_ext <;> simp only [Cut.regular] <;> omega

theorem regular_E (p : Fits x s) (zero : s.e x=0)
    (hr : s.hr=x.hr) (hb : s.hb=x.hb) (hp : s.p=0) :
    s.E x=0 ↔ x.j-s.j≤x.width := by
  obtain ⟨n,g,_⟩ := p.regular_eq zero hr hb hp
  have m := p.change.1
  have i : s.I x=x.i := by rw [Short.I,hr,Cut.i]
  have j : s.J x=x.l := by rw [Short.J,hb,Cut.l]
  have z := x.plateau n
  have y : s.M x=x.m+2*(x.j-s.j) := by omega
  unfold Short.E net
  rw [zero,hp,i,j,y]
  unfold Cut.width
  unfold Cut.c at z
  omega

theorem alt_E (u : x.Twin) : x.alternate.E x=0 := by
  obtain ⟨_,m,r,b,i,l,_,_⟩ := u
  have v := x.bounds x.m0
  have k : x.a=0 ∧ x.b=0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := v
    omega
  have n : x.alternate.M x=0 := by
    have a := (x.alternate_fits (by unfold Cut.Twin;omega)).change.1
    simp only [Short.e,Short.j,Cut.alternate,Cut.j] at a ⊢
    omega
  have v1 : x.alternate.I x=x.i := rfl
  have v2 : x.alternate.J x=x.l := rfl
  have e : x.alternate.e x=1 := by simp [Cut.alternate,Short.e];omega
  rw [Short.E,net,n,e,v1,v2,i,l,m,r,b,k.1,k.2]
  simp [Cut.alternate,circles,island,A];decide

end Fits

namespace Completion
variable {x : Cut} (y : Completion x)
theorem optimal_layer (h : y.cost=x.value) : Layer x y.s := by
  obtain ⟨hr,hb,p,le⟩ := y.forced h
  by_cases z : y.s.e x=0
  · obtain ⟨n,_,q⟩ := y.fits.regular_eq z hr hb p
    exact .inl ⟨_,n,(y.fits.regular_E z hr hb p).mp (y.equality.mp h).1,q⟩
  · have d := y.fits.delta
    have w : y.s.e x=1 := by omega
    obtain ⟨m,_,j,_,_,r,b,i,l⟩ := y.exception h w
    have k0 := y.fits.k0
    have u := y.fits.wf
    have v := y.fits.wg
    have t := y.fits.cap2
    unfold Short.e Short.j Cut.j at *
    right
    refine ⟨⟨by omega,m,r,b,?_,?_,by omega,by omega⟩,?_⟩
    · rw [Short.I,hr] at i;exact i
    · rw [Short.J,hb] at l;exact l
    apply short_ext <;> simp only [Cut.alternate] <;> omega
end Completion

theorem regular_j (x : Cut) (t : Int) : (x.regular t).j=x.j-t := by
  simp only [Short.j,Cut.j,Cut.regular];omega

theorem Layer.attain {x s} (l : Layer x s) :
    ∃ y : Completion x, y.s=s ∧ y.cost=x.value := by
  have ok : Fits x s ∧ s.E x=0 ∧ s.h=x.h := by
    rcases l with ⟨t,n,b,rfl⟩|⟨v,rfl⟩
    · have f := x.regular_fits n (Int.le_trans b x.width_info.2.1)
      refine ⟨f,?_,rfl⟩
      rw [f.regular_E (by simp [Short.e,Cut.regular]) rfl rfl rfl,regular_j];omega
    · exact ⟨x.alternate_fits v,Fits.alt_E v,rfl⟩
  obtain ⟨w,u,k⟩ := Wiring.attain ok.1
  let y : Completion x := ⟨s,ok.1,w⟩
  exact ⟨y,rfl,y.equality.mpr ⟨ok.2.1,ok.2.2,u,k⟩⟩

theorem layer_iff (x : Cut) (s : Short) :
    (∃ y : Completion x, y.s=s ∧ y.cost=x.value) ↔ Layer x s := by
  constructor
  · rintro ⟨y,rfl,h⟩;exact y.optimal_layer h
  · exact Layer.attain

theorem twin_width {x : Cut} (v : x.Twin) : x.width=0 := by
  have h := x.bounds x.m0
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  obtain ⟨_,m,r,b,i,l,_,_⟩ := v
  have t : x.threshold=0 := by unfold Cut.threshold;omega
  have j := x.width_info
  have k : x.slack=0 := by simp [Cut.slack,t,m,pos,Cut.connected,Cut.c,circles,r,b];decide
  omega

theorem regular_injective {x : Cut} {i j : Int} (h : x.regular i=x.regular j) : i=j := by
  have u := congrArg Short.j h
  rw [regular_j,regular_j] at u
  omega

theorem regular_ne_alternate (x : Cut) (t : Int) : x.regular t≠x.alternate := by
  intro v
  have := congrArg Short.k v
  simp only [Cut.alternate,Cut.regular] at this
  omega
end Bicolor
