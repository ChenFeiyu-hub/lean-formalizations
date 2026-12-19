import Phase.Products

/-! Partial matchings. A packet contains a sublist of the source list in
its inherited order and an injective list of targets in the same order.
There is no arbitrary permutation of selected pairs. -/
namespace Bicolor.Phase.Selection
open Incidence
set_option maxHeartbeats 1600000

def choose : Nat → Nat → Int
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => choose n (k+1)+choose n k

def fall : Nat → Nat → Int
  | _,0 => 1
  | n,k+1 => (n:Int)*fall (n-1) k

theorem alt (n k : Nat) : fall n (k+1)=((n:Int)-k)*fall n k := by
  induction k generalizing n with
  | zero => simp [fall]
  | succ k ih =>
    cases n with
    | zero => simp [fall]
    | succ n =>
      conv => rhs; rw [fall]
      rw [fall,Nat.add_sub_cancel,ih]
      have a : (n:Int)-k=↑(n+1:Nat)-↑(k+1:Nat) := by omega
      rw [a];ac_rfl

theorem choose_fall (n k : Nat) : fall n k=choose n k*Directed.fac k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [fall,choose]
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [fall,Nat.add_sub_cancel,choose,Int.add_mul,←ih,Directed.fac,
        ←Int.mul_assoc,Int.mul_comm (choose n k),Int.mul_assoc,←ih,alt,←Int.add_mul]
      congr 1;omega

def increasing (s : List Nat) (k : Nat) (x : List Nat) :=
  x.Sublist s ∧ x.length=k

theorem subsets (s : List Nat) (p : s.Nodup) (k : Nat) :
    Count (increasing s k) (choose s.length k) := by
  induction s generalizing k with
  | nil =>
    cases k with
    | zero => exact (Count.unit []).congr (by simp [increasing])
    | succ k => rw [List.length_nil,choose];exact Count.zero (by simp [increasing])
  | cons a s ih =>
    obtain ⟨h,r⟩ := List.nodup_cons.mp p
    cases k with
    | zero =>
      rw [choose]
      apply (Count.unit []).congr
      intro x;cases x <;> simp [increasing]
    | succ k =>
      rw [List.length_cons,choose]
      have g := (ih r k).via (a::·) (by simp)
      have y (x) (u : increasing s (k+1) x) (t : ∃w,increasing s k w ∧ a::w=x) : False := by
        obtain ⟨_,_,rfl⟩ := t;exact h (u.1.subset (.head _))
      apply ((ih r (k+1)).union g y).congr
      intro x
      unfold increasing
      rw [List.sublist_cons_iff]
      constructor
      · rintro (⟨m,n⟩|⟨w,⟨m,n⟩,rfl⟩)
        · exact ⟨.inl m,n⟩
        · exact ⟨.inr ⟨w,rfl,m⟩,by simp [n]⟩
      · rintro ⟨h|⟨w,rfl,m⟩,n⟩
        · exact .inl ⟨h,n⟩
        · exact .inr ⟨_,⟨m,Nat.succ.inj n⟩,rfl⟩

end Bicolor.Phase.Selection
