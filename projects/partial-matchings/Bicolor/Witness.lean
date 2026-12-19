import Bicolor.Pairing
namespace Bicolor.Raw
open Routing Edits
set_option maxHeartbeats 1800000

/-- Each item has its own portion of the original boundary graph,
    and its actual same-color opposite-side bonds close a single cycle. -/
inductive ShortBatch : List Coupon → D → D → Prop where
  | nil : ShortBatch [] 0 0
  | cons {cs c d e r t} {k : Nat} :
      Source (used c) d → Sew d e → Empty e →
      mass (used c)=2*(k:Int)+2 → Parts e.body [.C k] →
      ShortBatch cs r t → ShortBatch (c::cs) (d+r) (e+t)

theorem ShortBatch.make {cs : List Coupon} {d} (s : Source (cs.flatMap used) d) :
    ∃ e b, ShortBatch cs d e ∧ Sew d e ∧ Empty e ∧ Parts e.body b ∧
      Shape (cs.flatMap used) b ∧ total tiny b=(tally cs).k ∧
      total square b=fours (tally cs) ∧ total oddP b=0 ∧ total big b=0 := by
  induction cs generalizing d with
  | nil =>
    rw [s.empty rfl]
    exact ⟨_,_,.nil,.stay _,by simp [Empty],.nil,.nil,rfl,rfl,rfl,rfl⟩
  | cons c cs ih =>
    rw [List.flatMap_cons] at s ⊢
    obtain ⟨d,r,rfl,h,v⟩ := s.split
    obtain ⟨t,b,p,q,z,m,n,u,f,w,g⟩ := ih v
    obtain ⟨k,a,i,j,o⟩ := coupon_component c
    have tr := Shape.cycle (Coupon_ring c) a
    obtain ⟨e,st,em,pr⟩ := tr.realize h
    refine ⟨_,_,.cons h st em a pr p,st.beside q,fun x y=>by simp [em x y,z x y],
      pr.plus m,tr.plus n,?_⟩
    have := add_tally [c] cs
    simp only [List.singleton_append] at this
    simp [total,u,f,w,g,i,j,o,oddP,this.1,this.2]

/-- All prescribed types of short components in the same labelled
    completion, plus a residual spectrum free of unclaimed short cycles. -/
def Implements {p : Problem} (a : Analysis p) (cs : List Edge) (y : Completion a.cut) :=
  ∃ d e r t l b,
    a.keys.Perm (y.s.coupons.flatMap used++l) ∧
    a.data=d+r ∧ a.data.body+bonds cs=e.body+t.body ∧
    ShortBatch y.s.coupons d e ∧
    Source l r ∧ Sew r t ∧ Empty t ∧ Parts t.body b ∧ Shape l b ∧
    total tiny b=0 ∧ total square b=0 ∧ total oddP b=y.w.u ∧ total big b=y.w.L

namespace Analysis
variable {p : Problem} (a : Analysis p)
theorem realize_all (y : Completion a.cut) (v : Exhausted a.cut y.s) :
    ∃ cs, Bij p.f p.g cs ∧ Implements a cs y ∧
      Minimum (Reaches (full p.f p.g cs)) id y.cost := by
  let cs := y.s.coupons
  have tc : tally cs=y.s := tally_coupons y.fits
  obtain ⟨l,q⟩ := pick_coupons a.split.counts (cs:=cs) (by rw [tc]; exact y.fits)
  obtain ⟨d,r,de,h,s⟩ := (a.split.source.perm q).split
  obtain ⟨e,b,sh,st,em,pr,tr,i,j,o,k⟩ := ShortBatch.make h
  obtain ⟨m,w,u1,u2,u3,u4⟩ := residual_spectrum a.split.counts q y.w tc v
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

theorem optimal_pair :
    ∃ σ τ, ∃ y : Completion a.cut, Functions p σ τ ∧
      y.s=canonical a.cut ∧ Implements a (links p σ τ) y ∧
      Minimum (Reaches (full p.f p.g (links p σ τ))) id a.cut.value := by
  obtain ⟨y,c,e,h⟩ := canonical_minimizer a.cut
  obtain ⟨cs,v,i,k⟩ := a.realize_all y e
  obtain ⟨σ,τ,f,pe⟩ := Bij.functions (p:=p) v
  refine ⟨σ,τ,y,f,c,?_,by rw [full_perm _ _ pe,←h];exact k⟩
  have he : bonds (links p σ τ)=bonds cs := cancel (full_perm p.f p.g pe)
  unfold Implements at *
  rw [he]
  exact i
/-- For a *fixed* pair, project the actual component spectrum. For an
    arbitrary successful script its excess includes the extra cost above
    that pair's minimum. All five summands are nonnegative. -/
theorem fixed_pair {σ τ} (v : Functions p σ τ) :
    let g := full p.f p.g (links p σ τ)
    ∃ (y : Completion a.cut) (before after : State),
      Parts (p.f.graph+p.g.graph) before ∧ Parts g after ∧ Ledger y before after ∧
      Minimum (Reaches g) id y.cost ∧
      (∀ i, Reaches g i →
        0 ≤ i-y.cost ∧ 0 ≤ y.s.E a.cut ∧ 0 ≤ a.cut.h-y.s.h ∧
        0 ≤ y.oddExtra ∧ 0 ≤ y.cycleExtra ∧
        i-a.cut.value=(i-y.cost)+y.s.E a.cut+(a.cut.h-y.s.h)+y.oddExtra+y.cycleExtra) ∧
      (y.cost=a.cut.value ↔ y.s.E a.cut=0 ∧ y.s.h=a.cut.h ∧
        y.w.u=q a.cut.a a.cut.b (y.s.M a.cut) ∧ y.w.L=y.s.C a.cut) := by
  obtain ⟨b,f,_⟩ := a.split.hidden.parts
  obtain ⟨z,e⟩ := a.present ((functions_iff p σ τ).mp v)
  obtain ⟨y,t⟩ := project_shape a.split.counts z.shape
  have h := a.ledger f z y t
  have k := a.after f z
  have m := k.price.exact (z.valid.simple p.distinct)
  rw [e,h.account] at m
  rw [e] at k
  refine ⟨y,_,_,a.before f,k,h,m,?_,y.equality⟩
  intro i r
  have hi : y.cost≤i := m.1 i r
  obtain ⟨u,w,j,l⟩ := y.terms
  refine ⟨by omega,u,w,j,l,?_⟩
  have d := y.exact_gap
  unfold Completion.gap at d
  omega

end Analysis
end Bicolor.Raw
