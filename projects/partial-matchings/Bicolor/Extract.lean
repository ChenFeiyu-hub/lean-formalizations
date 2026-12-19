import Bicolor.Census
namespace Bicolor.Raw
open Routing Tip K
set_option maxHeartbeats 1600000

structure Extract (s : Bool) (m : S → Bool) (g : G) (i : Int) where
  keys : List K
  active : D
  fixed : G
  paid : Int
  names : List S
  source : Source keys active
  frozen : F fixed paid
  sides : ∀ k∈keys,k.side=s
  reconstruct : g=fixed+active.body+active.ports s
  select : active.ports s=mask m g
  noneOther : active.ports (!s)=0
  ports : active.ports s=holes names
  count : ∀ c,countNames c names=countPorts c keys
  amount : 2*paid+active.w=2*i-oddLen keys+weight s keys

namespace Extract
variable {g h : G} {m : S → Bool} {s : Bool} {i j : Int} {x y : S} {n : Nat}
noncomputable def frozenOnly (p : F g i) (e : mask m g=0) : Extract s m g i :=
  ⟨[],0,g,i,[],.nil,p,by simp,by simp,by simp [e],by simp,rfl,
   by intro c;rfl,by cases s <;>simp [weight,oddLen,countPorts,total]⟩

noncomputable def append (a : Extract s m g i) (b : Extract s m h j) : Extract s m (g+h) (i+j) :=
  ⟨a.keys++b.keys,a.active+b.active,a.fixed+b.fixed,a.paid+b.paid,a.names++b.names,
   a.source.add b.source,a.frozen.plus b.frozen,
   by intro k r;rcases List.mem_append.mp r with l|l;exact a.sides k l;exact b.sides k l,
   by conv => lhs; rw [a.reconstruct,b.reconstruct]
      rw [db,dp];ac_rfl,
   by rw [dp,a.select,b.select,mask_add],
   by rw [dp,a.noneOther,b.noneOther,add0],
   by rw [dp,a.ports,b.ports,holes_app],
   by intro c; have u:=a.count c;have v:=b.count c;unfold countNames countPorts at *;rw [total_append,total_append,u,v],
   by have r:=a.amount;have t:=b.amount;cases s <;>
        simp [weight,oddLen,countPorts,total_append] at * <;> omega⟩

noncomputable def single (p : P x y n g) (u : m x=true) (v : m y=false) :
    Extract s m (path x y g) (fee n) := by
  let k := tail s x.c n
  let d := post s x+solid (U y) 0+solid g (3*n)
  have c : (!y.c)=shade x.c n := by
    have e := p.parity
    unfold shade
    cases a : x.c <;> cases b : y.c <;> simp [a,b] at e ⊢ <;> omega
  have q : Ready [k] k.L k.R d := ⟨x,y,n,g,p,rfl,c,by simp [k,mass,total,K.len],rfl⟩
  exact ⟨[k],d,0,0,[x],.atom q,.nil,by simp [k,K.side],
    by simp [d,path,post,solid];ac_rfl,
    by simp [d,path,post,solid,mask_void m p.noU,u,v],
    by simp [d,post,solid],by simp [d,post,solid,holes],
    by intro b;simp [countNames,countPorts,k,total,K.L,K.R,units],
    by cases s <;> cases a : x.c <;>
         simp [d,k,post,solid,fee,oddLen,total,weight,countPorts,K.L,K.R,K.len,units,a] <;> omega⟩

noncomputable def straight (p : P x y (2*n) g) (u : m x=true) (v : m y=true)
    (a : x.c=true) (b : y.c=false) :
    Extract s m (path x y g) (fee (2*n)) := by
  let k := bar s n
  let d := post s x+post s y+solid g (3*(↑(2*n):Int))
  have q : Ready [k] k.L k.R d := ⟨x,y,_,g,p,a,b,by simp [k,mass,total,K.len],rfl⟩
  exact ⟨[k],d,0,0,[x,y],.atom q,.nil,by simp [k,K.side],
    by simp [d,path,post,solid];ac_rfl,
    by simp [d,path,post,solid,mask_void m p.noU,u,v],
    by simp [d,post,solid],by simp [d,post,solid,holes],
    by intro c;simp [countNames,countPorts,k,total,K.L,K.R,units,a,b],
    by cases s <;>simp [d,k,post,solid,fee,oddLen,total,weight,countPorts,K.L,K.R,K.len,units] <;> omega⟩

noncomputable def same (p : P x y (2*n+1) g) (u : m x=true) (v : m y=true) (c : x.c=y.c) :
    Extract s m (path x y g) (fee (2*n+1)) := by
  let k := loop s x.c n
  let d := post s x+post s y+solid g (3*(↑(2*n+1):Int))
  have q : Ready [k] k.L k.R d := ⟨x,y,_,g,p,rfl,c.symm,by simp [k,mass,total,K.len],rfl⟩
  exact ⟨[k],d,0,0,[x,y],.atom q,.nil,by simp [k,K.side],
    by simp [d,path,post,solid];ac_rfl,
    by simp [d,path,post,solid,mask_void m p.noU,u,v],
    by simp [d,post,solid],by simp [d,post,solid,holes],
    by intro b;simp [countNames,countPorts,k,total,K.L,K.R,units,c],
    by cases s <;>cases a : x.c <;>
      simp [d,k,post,solid,fee,oddLen,total,weight,countPorts,K.L,K.R,K.len,units,a] <;> omega⟩

theorem exists_of (s : Bool) (m : S → Bool) (p : F g i) :
    Nonempty (Extract s m g i) := by
  induction p with
  | nil => exact ⟨frozenOnly .nil (by simp)⟩
  | plus _ _ a b =>
    obtain ⟨x⟩ := a; obtain ⟨y⟩ := b
    exact ⟨x.append y⟩
  | closed p c => exact ⟨frozenOnly (.closed p c) (mask_void _ (by intro x;simp [p.noU]))⟩
  | @opened x y n g p =>
    cases u : m x <;> cases v : m y
    · exact ⟨frozenOnly (.opened p) (by simp [path,mask_void m p.noU,u,v])⟩
    · rw [show path x y g=path y x g by unfold path;ac_rfl]
      exact ⟨single p.flip v u⟩
    · exact ⟨single p u v⟩
    · have q := p.parity
      by_cases e : x.c=y.c
      · rw [if_pos e] at q
        have t := show n=2*(n/2)+1 by omega
        rw [t] at p ⊢
        exact ⟨same p u v e⟩
      · rw [if_neg e] at q
        have t := show n=2*(n/2) by omega
        rw [t] at p ⊢
        cases h : x.c
        · have a : y.c=true := by cases k : y.c <;> simp [k,h] at e ⊢
          rw [show path x y g=path y x g by unfold path;ac_rfl]
          exact ⟨straight p.flip v u a h⟩
        · have a : y.c=false := by cases k : y.c <;> simp [k,h] at e ⊢
          exact ⟨straight p u v h a⟩
end Extract
end Bicolor.Raw
