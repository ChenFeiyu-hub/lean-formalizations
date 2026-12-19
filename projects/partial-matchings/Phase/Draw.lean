import Phase.Pascal

/-! Ordered drawing without replacement, including the empty case and
impossible sizes. The unused list retains actual names. -/
namespace Bicolor.Phase.Selection
open Incidence
set_option maxHeartbeats 1700000

def ordered (s : List Nat) (k : Nat) (x : List Nat) :=
  x.Nodup ∧ x ⊆ s ∧ x.length=k

variable {s x y : List Nat} {a k : Nat}
theorem remove (h : s.Nodup) (w : a∈s) : a∉s.erase a :=
  (List.nodup_cons.mp ((List.perm_cons_erase w).nodup h)).1

theorem draw_one (h : s.Nodup) :
    ordered s (k+1) (a::x) ↔ a∈s ∧ ordered (s.erase a) k x := by
  constructor
  · rintro ⟨p,q,r⟩
    obtain ⟨u,v⟩ := List.nodup_cons.mp p
    refine ⟨q (.head _),v,?_,Nat.succ.inj r⟩
    intro i m
    have z : i≠a := by intro b;subst i;exact u m
    exact (List.mem_erase_of_ne z).mpr (q (.tail _ m))
  · rintro ⟨z,u,v,w⟩
    refine ⟨List.nodup_cons.mpr ⟨fun m => remove h z (v m),u⟩,?_,by simp [w]⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact z
    · exact List.mem_of_mem_erase (v m)

theorem draws (s : List Nat) (h : s.Nodup) (k : Nat) :
    Count (ordered s k) (fall s.length k) := by
  induction k generalizing s with
  | zero =>
    rw [fall]
    apply (Count.unit []).congr
    intro v;cases v <;> simp [ordered]
  | succ k ih =>
    have z (i) (m : i∈s) : Count (ordered (s.erase i) k) (fall (s.length-1) k) := by
      have a := ih _ (h.erase i)
      rwa [List.length_erase_of_mem m] at a
    have w := Count.rows s h (fun i => ordered (s.erase i) k)
      (fun _ => fall (s.length-1) k) z
    rw [total_const,←fall] at w
    apply (w.via (fun p => p.1::p.2) ?_).congr
    · intro x
      constructor
      · rintro ⟨⟨a,v⟩,m,rfl⟩
        exact (draw_one h).mpr m
      · intro m
        cases x with
        | nil => simp [ordered] at m
        | cons a x => exact ⟨(a,x),(draw_one h).mp m,rfl⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩ r; obtain ⟨rfl,rfl⟩ := List.cons.inj r; rfl

def unused (s : List Nat) : List Nat → List Nat
  | [] => s
  | a::x => unused (s.erase a) x

theorem left_over (h : s.Nodup) (u : ordered s k x) :
    (unused s x).Nodup ∧ (unused s x).length=s.length-k ∧
      ∀i,i∈unused s x ↔ i∈s ∧ i∉x := by
  induction x generalizing k s with
  | nil =>
    have := u.2.2.symm;subst k;simp [unused,h]
  | cons a x ih =>
    cases k with
    | zero => simp [ordered] at u
    | succ k =>
      obtain ⟨w,q⟩ := (draw_one h).mp u
      obtain ⟨f,g,r⟩ := ih (h.erase _) q
      refine ⟨f,by rw [unused,g,List.length_erase_of_mem w];omega,?_⟩
      intro i
      rw [unused,r]
      by_cases e : i=a
      · subst i;simp [remove h w]
      · simp [e,List.mem_erase_of_ne e]

abbrev Packet := List Nat × List Nat
def selects (s t : List Nat) (k : Nat) (p : Packet) :=
  increasing s k p.1 ∧ ordered t k p.2

def J (x y r : Nat) := choose x r*choose y r*Directed.fac r

theorem partial_count {t : List Nat} (u : s.Nodup) (v : t.Nodup) (k : Nat) :
    Count (selects s t k) (J s.length t.length k) := by
  have a := (subsets _ u k).times (draws _ v k)
  rw [choose_fall,←Int.mul_assoc] at a;exact a

theorem selects.remainder {t : List Nat} {p : Packet} (w : selects s t k p)
    (u : s.Nodup) (v : t.Nodup) :
    (unused s p.1).Nodup ∧ (unused t p.2).Nodup ∧
    (unused s p.1).length=s.length-k ∧ (unused t p.2).length=t.length-k ∧
    (∀i,i∈unused s p.1 ↔ i∈s ∧ i∉p.1) ∧ (∀i,i∈unused t p.2 ↔ i∈t ∧ i∉p.2) := by
  have g : ordered s k p.1 := ⟨w.1.1.nodup u,w.1.1.subset,w.1.2⟩
  obtain ⟨a,b,c⟩ := left_over u g
  obtain ⟨d,e,f⟩ := left_over v w.2
  exact ⟨a,d,b,e,c,f⟩

end Bicolor.Phase.Selection
