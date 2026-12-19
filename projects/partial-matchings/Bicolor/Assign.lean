import Bicolor.Inventory
namespace Bicolor.Raw
open Routing Mode
set_option maxHeartbeats 1300000

def orient : M → Bool → Arc
  | (s,B),f => bridgeArc s f
  | (s,L c),_ => loopArc s c
  | (s,T c t),f => tailArc s c t f

def Assign (l : List M) (a : List Arc) :=
  ∃ v : List (M × Bool), l.Perm (v.map Prod.fst) ∧
    a.Perm (v.map (fun p => orient p.1 p.2))

namespace Assign
variable {l r : List M} {a b : List Arc} {m : M}

theorem nil : Assign [] [] := ⟨[],.refl _,.refl _⟩
theorem one (m : M) (f : Bool) : Assign [m] [orient m f] := ⟨[(m,f)],.refl _,.refl _⟩
theorem append (x : Assign l a) (y : Assign r b) : Assign (l++r) (a++b) := by
  obtain ⟨v,e,h⟩ := x
  obtain ⟨w,k,p⟩ := y
  exact ⟨v++w,by rw [List.map_append];exact e.append k,by rw [List.map_append];exact h.append p⟩
theorem perm (x : Assign l a) (h : l.Perm r) (e : a.Perm b) : Assign r b := by
  obtain ⟨v,t,w⟩ := x
  exact ⟨v,h.symm.trans t,e.symm.trans w⟩
theorem pop (p : Assign (m::l) a) :
    ∃ f b, a.Perm (orient m f::b) ∧ Assign l b := by
  obtain ⟨v,t,w⟩ := p
  obtain ⟨⟨u,f⟩,s,q,e,h⟩ := peel Prod.fst v t.symm
  change u=m at e
  subst u
  exact ⟨f,_,w.trans (q.map _),s,h.symm,.refl _⟩

theorem split (p : Assign (l++r) a) :
    ∃ b c, a.Perm (b++c) ∧ Assign l b ∧ Assign r c := by
  induction l generalizing a with
  | nil => exact ⟨[],a,.refl _,nil,p⟩
  | cons m l ih =>
    obtain ⟨f,b,v,q⟩ := pop p
    obtain ⟨c,d,h,u,w⟩ := ih q
    exact ⟨_,_,v.trans (h.cons _),(one _ _).append u,w⟩

theorem sorted {n} (p : Assign (List.replicate n m) a) :
    ∃ i, i≤n ∧ a.Perm (batch (orient m true) (orient m false) n i) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨l,u,v⟩ := p
    have e := u.length_eq
    simp at e
    have : l=[] := List.length_eq_zero_iff.mp e.symm
    subst l
    exact ⟨0,Nat.le_refl _,v⟩
  | succ n ih =>
    rw [List.replicate_succ] at p
    obtain ⟨f,b,v,q⟩ := pop p
    obtain ⟨i,e,h⟩ := ih q
    cases f
    · refine ⟨i,by omega,v.trans ?_⟩
      simp only [batch,Nat.min_eq_left e,Nat.min_eq_left (by omega : i≤n+1),
        show n+1-i=(n-i)+1 by omega,List.replicate_succ] at h ⊢
      apply List.perm_iff_count.mpr
      intro x
      have k := h.count_eq x
      simp only [List.count_cons,List.count_append] at *
      omega
    · refine ⟨i+1,by omega,v.trans ?_⟩
      simpa only [batch,Nat.min_eq_left e,Nat.min_eq_left (by omega : i+1≤n+1),
        Nat.add_sub_add_right,List.replicate_succ,List.cons_append] using h.cons (orient m true)

theorem loop {n s c} (p : Assign (List.replicate n (s,L c)) a) :
    a.Perm (List.replicate n (loopArc s c)) := by
  obtain ⟨i,_,k⟩ := sorted p
  apply k.trans
  apply List.perm_iff_count.mpr
  intro x
  simp [batch,orient,List.count_replicate]
  split <;> omega

theorem toSite {t : Site} {s} (p : Assign (request t s) a) :
    ∃ d, a.Perm (t.arcs s d) := by
  obtain ⟨_,_,e1,h,b1⟩ := p.split
  obtain ⟨_,_,e2,h,b2⟩ := h.split
  obtain ⟨_,_,e3,h,b3⟩ := h.split
  obtain ⟨_,_,e4,h,b4⟩ := h.split
  obtain ⟨_,_,e5,h,b5⟩ := h.split
  obtain ⟨_,_,e6,h,b6⟩ := h.split
  obtain ⟨bb,_,v1⟩ := b1.sorted
  obtain ⟨br,_,v2⟩ := b2.sorted
  obtain ⟨rb,_,v3⟩ := b3.sorted
  obtain ⟨rr,_,v4⟩ := b4.sorted
  obtain ⟨m,_,v5⟩ := b5.sorted
  have h0 := e6.trans (h.loop.append b6.loop)
  have h1 := e5.trans (h0.append v5)
  have h2 := e4.trans (h1.append v4)
  have h3 := e3.trans (h2.append v3)
  have h4 := e2.trans (h3.append v2)
  exact ⟨⟨m,rr,rb,br,bb⟩,e1.trans (h4.append v1)⟩

theorem repeated (m : M) (b : Bool) (n : Nat) :
    Assign (List.replicate n m) (List.replicate n (orient m b)) := by
  induction n with
  | zero => exact nil
  | succ n ih => simp only [List.replicate_succ];exact (one m b).append ih

theorem batch_ok (m : M) (n i : Nat) :
    Assign (List.replicate n m) (batch (orient m true) (orient m false) n i) := by
  have p := (repeated m true (min i n)).append (repeated m false (n-min i n))
  apply p.perm _ (.refl _)
  apply List.perm_iff_count.mpr
  intro x
  simp [List.count_replicate];split <;> omega

theorem ofSite (t : Site) (s : Bool) (d : Pick) : Assign (request t s) (t.arcs s d) := by
  exact ((((((repeated (s,L true) true t.r).append (repeated (s,L false) true t.b)).append
    (batch_ok (s,B) t.m d.m)).append (batch_ok (s,T true true) t.rr d.rr)).append
    (batch_ok (s,T true false) t.rb d.rb)).append (batch_ok (s,T false true) t.br d.br)).append
    (batch_ok (s,T false false) t.bb d.bb)
end Assign
end Bicolor.Raw
