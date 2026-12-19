import Bicolor.Optimal
namespace Bicolor.Raw
open Edits Routing Tip
set_option maxHeartbeats 1400000

/-- A residual optimum cannot contain an unreported short cycle, even
    if the *inventory* still admits other arrangements with such a cycle. -/
theorem tight_shape {xs l i} (p : Cover EndPart xs l i)
    (low : ∀ d, Packing l d → i+2*cost xs ≤ d) :
    ∃ a, Shape l a ∧ total tiny a=0 ∧ total square a=0 ∧
      total oddP a=i ∧ total big a=cost xs := by
  induction p with
  | nil => exact ⟨_,.nil,rfl,rfl,rfl,rfl⟩
  | @cons a b l r t i j q rem e ih =>
    have head : Cover EndPart [a] l (i+0) := .cons q .nil (by simp)
    obtain ⟨d,u,du⟩ := unpack head
    have nr : ∀ k, Packing r k → j+2*cost b ≤ k := by
      intro k f
      have h := low _ (.perm e.symm (.add u f))
      simp only [cost] at du h
      omega
    obtain ⟨a',f,g,h,v,z⟩ := ih nr
    have w := q.2
    split at w
    · rename_i isLine
      obtain ⟨x,y,k,hk⟩ := w
      let m := (mass l-1).toNat
      have t := k.length_info
      have o : (m:Int)%2=ov x y := by
        unfold m ov
        cases x <;> cases y <;> simp [socketColor] at t ⊢ <;> omega
      refine ⟨_,.perm e.symm (.plus (.line k (n:=m) (by unfold m;omega) o) f),?_⟩
      simp [total,oddP,big,square,tiny,cost,isLine,o,g,h,v,z];omega
    · rename_i isCircle
      obtain ⟨k,hk⟩ := w
      obtain ⟨w',m',y⟩ := unpack rem
      have pay := low _ (.perm e.symm (.add (.ring k) m'))
      have bad : ¬ (mass l=2 ∨ mass l=4) := by
        rintro (ht|ht) <;> simp [cost,isCircle,value,ht] at pay <;> omega
      have t : 1 ≤ mass l ∧ mass l%2=0 := by
        obtain ⟨s,c,y⟩ := k
        simpa [socketColor] using y.length_info
      let m := ((mass l-6)/2).toNat
      have eq : mass l=2*((m+2:Nat):Int)+2 := by unfold m; omega
      refine ⟨_,.perm e.symm (.plus (.cycle k eq) f),?_⟩
      simp [total,oddP,big,square,tiny,cost,isCircle,g,h,v,z];omega

namespace Analysis
variable {p : Problem} (a : Analysis p)
theorem residual_lower (y : Completion a.cut) (v : y.cost=a.cut.value)
    {cs r} (q : a.keys.Perm (cs.flatMap used++r)) (tc : tally cs=y.s)
    (d) (w : Packing r d) : y.w.u+2*y.w.L ≤ d := by
  have h := Packing.perm q.symm ((coupons_pack cs).add w)
  obtain ⟨e,j,se,z,pr,k⟩ := h.realize a.split.source
  obtain ⟨_,bj,eq⟩ := se.out z a.left a.right
  have lo := a.lower bj (((a.split.hidden.plus pr).move (a.agreement eq) rfl).pay)
  have he := record_bill a.split cs y tc.symm
  omega

theorem optimal_residual (y : Completion a.cut) (v : y.cost=a.cut.value)
    {cs r} (q : a.keys.Perm (cs.flatMap used++r)) (tc : tally cs=y.s) :
    ∃ b, Shape r b ∧ total tiny b=0 ∧ total square b=0 ∧
      total oddP b=y.w.u ∧ total big b=y.w.L := by
  have gen (s : Short) (w : Wiring a.cut s) (e : tally cs=s)
      (h : ∀ d, Packing r d → w.u+2*w.L ≤ d) :
      ∃ b, Shape r b ∧ total tiny b=0 ∧ total square b=0 ∧
      total oddP b=w.u ∧ total big b=w.L := by
    subst s
    have u : Assign (r.map req) ((tally cs).pool a.cut w.d w.e) :=
      ((Assign.ofSite _ _ _).append (Assign.ofSite _ _ _)).perm
        (residual a.split.counts q).symm (.refl _)
    exact tight_shape (exchange w.spliced (cap w.joined.done (contractions w.joined u.run))) h
  exact gen _ y.w tc (a.residual_lower y v q tc)

theorem realize_optimal (y : Completion a.cut) (v : y.cost=a.cut.value) :
    ∃ cs, Bij p.f p.g cs ∧ Implements a cs y ∧
      Minimum (Reaches (full p.f p.g cs)) id y.cost := by
  let cs := y.s.coupons
  have tc : tally cs=y.s := tally_coupons y.fits
  obtain ⟨l,q⟩ := pick_coupons a.split.counts (cs:=cs) (by rw [tc]; exact y.fits)
  obtain ⟨d,r,de,h,s⟩ := (a.split.source.perm q).split
  obtain ⟨e,b,sh,st,em,pr,tr,i,j,o,k⟩ := ShortBatch.make h
  obtain ⟨m,w,u1,u2,u3,u4⟩ := a.optimal_residual y v q tc
  obtain ⟨t,se,et,ph⟩ := w.realize s
  have all : Sew a.data (e+t) := de.symm ▸ (st.beside se)
  obtain ⟨bondsList,bj,eq⟩ := all.out (fun x z => by simp [em x z,et x z]) a.left a.right
  refine ⟨_,bj,⟨d,e,r,t,l,m,q,de,eq.symm,sh,s,se,et,ph,w,u1,u2,u3,u4⟩,?_⟩
  let z : Presented a :=
    ⟨_,bj,b++m,by rw [←eq];exact pr.plus ph,.perm q.symm (tr.plus w)⟩
  have stats : Stats y z.spectrum := by
    constructor <;> simp only [z,total_append,u1,u2,u3,u4,i,j,o,k,tc,Int.add_zero,Int.zero_add]
  obtain ⟨f,f1,_⟩ := a.split.hidden.parts
  have led := a.ledger f1 z y stats
  rw [←led.account]
  exact (a.after f1 z).price.exact (bj.simple p.distinct)

/-- Every predicted layer has an actual optimal pair of functions. -/
theorem physical_layers (s : Short) :
    Layer a.cut s ↔
    ∃ σ τ, ∃ y : Completion a.cut, Functions p σ τ ∧
      y.s=s ∧ y.cost=a.cut.value ∧ Implements a (links p σ τ) y ∧
      Minimum (Reaches (full p.f p.g (links p σ τ))) id a.cut.value := by
  constructor
  · intro h
    obtain ⟨y,rfl,v⟩ := h.attain
    obtain ⟨cs,b,i,k⟩ := a.realize_optimal y v
    obtain ⟨σ,τ,f,pe⟩ := Bij.functions (p:=p) b
    refine ⟨σ,τ,y,f,rfl,v,?_,by rw [full_perm _ _ pe,←v];exact k⟩
    have he : bonds (links p σ τ)=bonds cs := cancel (full_perm p.f p.g pe)
    unfold Implements at *
    rw [he]
    exact i
  · rintro ⟨_,_,y,_,rfl,v,_⟩
    exact y.optimal_layer v

/-- Each given optimal pair projects to a member of the classification. -/
theorem classify_pair {σ τ} (f : Functions p σ τ)
    (v : Minimum (Reaches (full p.f p.g (links p σ τ))) id a.cut.value) :
    ∃ (y : Completion a.cut) (before after : State),
    Parts (p.f.graph+p.g.graph) before ∧ Parts (full p.f p.g (links p σ τ)) after ∧
    Ledger y before after ∧ y.cost=a.cut.value ∧ Layer a.cut y.s ∧
    y.w.u=q a.cut.a a.cut.b (y.s.M a.cut) ∧ y.w.L=y.s.C a.cut := by
  obtain ⟨y,b,c,m,n,l,t,_,u⟩ := a.fixed_pair f
  obtain ⟨d,r,e⟩ := t.2
  obtain ⟨i,w,j⟩ := v.2
  have eq : y.cost=a.cut.value := by have := t.1 _ w; have := v.1 _ r; omega
  exact ⟨y,b,c,m,n,l,eq,y.optimal_layer eq,(u.mp eq).2.2⟩
end Analysis
end Bicolor.Raw
