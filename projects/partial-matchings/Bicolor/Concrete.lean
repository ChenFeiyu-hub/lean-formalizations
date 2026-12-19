import Bicolor.Labels
namespace Bicolor.Routing
set_option maxHeartbeats 1200000

def Phys (a : Arc) : Prop := ∀ i, (label a i).live

theorem Site.phys (f : Site) (s : Bool) (d : Pick) :
    ∀ a ∈ f.arcs s d, Phys a := by
  intro a ha
  simp only [arcs,batch,List.mem_append,List.mem_replicate] at ha
  repeat' first | rcases ha with ha|ha
  all_goals rcases ha with ⟨_,rfl⟩
  all_goals intro i c h
  all_goals cases c <;> simp [label,Strand.ports,exposed,bridgeArc,loopArc,tailArc,
    paint,Hue.has,Hue.r,Hue.b] at h ⊢

theorem label_live {xs : List Arc} (h : ∀ a ∈ xs, Phys a) :
    ∀ t ∈ labelAll xs, t.live := by
  intro t ht
  obtain ⟨⟨a,i⟩,u,rfl⟩ := List.mem_map.mp ht
  have ha : a ∈ (xs.zipIdx 0).map Prod.fst := List.mem_map.mpr ⟨_,u,rfl⟩
  rw [List.zipIdx_map_fst] at ha
  exact h a ha i

/-- A labelled contraction appends a concrete F-G bond to a partial walk.
    Closing a walk adds its last bond precisely for a circuit. -/
inductive Glue : List Strand → List Tour → Prop where
  | stop {xs} (d : Done (xs.map Strand.arc)) : Glue xs (xs.map Strand.seal)
  | link {xs ys x y tail} (r : xs.Perm (x::y::tail)) (p : Pin)
      (h : x.arc.dst = some p) (k : y.arc.src = some p)
      (meet : x.arc.hue.meet y.arc.hue = true)
      (next : Glue (x.link y p::tail) ys) : Glue xs ys

theorem Thread.lift {xs ys} (w : Thread xs ys) (l : List Strand)
    (sh : l.map Strand.arc=xs) :
    ∃ ts, Glue l ts ∧ ts.map Tour.mark=ys.map Arc.mark ∧ total Tour.odds ts=total odd ys := by
  induction w generalizing l with
  | stop d =>
    subst_vars
    refine ⟨_,.stop d,by simp [List.map_map,Function.comp_def,Strand.seal],?_⟩
    clear d
    induction l <;> simp [total,Strand.seal, *]
  | join p r h k meet _ ih =>
    rw [←sh] at r
    obtain ⟨x,y,t,q,u,v,e⟩ := lift_two Strand.arc l r
    obtain ⟨ts,g,m,o⟩ := ih (x.link y p::t) (by simp [Strand.link,u,v,e])
    exact ⟨_,.link q p (u ▸ h) (v ▸ k) (by rw [u,v]; exact meet) g,m,o⟩

theorem Glue.safe {l ts} (w : Glue l ts) (h : ∀ t ∈ l, t.live) :
    (l.flatMap Strand.ports).Perm (ts.flatMap Tour.ports) ∧ ∀ t ∈ ts, t.live := by
  induction w with
  | @stop l d =>
    induction l with
    | nil => simp
    | cons x xs ih =>
      have dp : x.arc.src=x.arc.dst := d _ (.head _)
      have cp := Strand.seal_perm dp
      have dl : Done (xs.map Strand.arc) := fun _ hp => d _ (.tail _ hp)
      have hh := h x (.head _)
      obtain ⟨p,v⟩ := ih dl (fun _ hp => h _ (.tail _ hp))
      simp only [List.map_cons,List.flatMap_cons]
      refine ⟨cp.append p,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|k
      · exact Shows.perm hh cp
      · exact v _ k
  | @link xs ys x y tail r p a b _ _ ih =>
    have g : ∀ t ∈ x::y::tail, t.live := fun _ hm => h _ (r.mem_iff.mpr hm)
    have cp := Strand.link_perm a b
    have u := g x (by simp)
    have v := g y (by simp)
    have w : (x.link y p).live := Shows.perm (Shows.add u v) cp
    have hh : ∀ t ∈ x.link y p::tail, t.live := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|k
      · exact w
      · exact g _ (by simp [k])
    obtain ⟨pe,z⟩ := ih hh
    refine ⟨(flat_perm _ r).trans (List.Perm.trans ?_ pe),z⟩
    simp only [List.flatMap_cons,←List.append_assoc]
    exact cp.append_right _

theorem Tour.find {t : Tour} (l : t.live) {c : Bool} (h : t.mark.hue.has c = true) :
    ∃ e r, t.bonds.Perm (e::r) ∧ e.color=c := by
  obtain ⟨z,u,v⟩ := l c h
  obtain ⟨e,k,s⟩ := List.mem_flatMap.mp u
  refine ⟨e,_,List.perm_cons_erase k,?_⟩
  simp [Bond.ends] at s
  rcases s with rfl|rfl <;> exact v

def cross (e f : Bond) (a b : List Bond) : List Bond :=
  ⟨e.color,e.f,f.g⟩ :: ⟨f.color,f.f,e.g⟩ :: a ++ b

theorem cross_perm {x y : Tour} {e f : Bond} {a b : List Bond}
    (u : x.bonds.Perm (e::a)) (v : y.bonds.Perm (f::b)) (k : e.color=f.color) :
    (x.ports++y.ports).Perm ((cross e f a b).flatMap Bond.ends) := by
  refine ((flat_perm Bond.ends u).append (flat_perm Bond.ends v)).trans ?_
  apply List.perm_iff_count.mpr
  intro i
  simp [cross,Bond.ends,List.count_cons,List.count_append,k]
  omega

def swapTour (x y : Tour) (e f : Bond) (a b : List Bond) : Tour :=
  ⟨x.mark.join y.mark,x.odds+y.odds,cross e f a b⟩

/-- Cross the two actual same-colored bonds, preserving all four labels. -/
inductive Rewire : List Tour → List Tour → Prop where
  | stop (l) : Rewire l l
  | swap {l r x y t e f a b} (p : l.Perm (x::y::t)) (cx : x.mark.free=false)
      (u : x.bonds.Perm (e::a)) (v : y.bonds.Perm (f::b)) (k : e.color=f.color)
      (meet : x.mark.hue.meet y.mark.hue = true)
      (next : Rewire (swapTour x y e f a b::t) r) : Rewire l r

theorem Splice.lift {xs ys} (s : Splice xs ys) (l : List Tour) (sh : l.map Tour.mark=xs)
    (alive : ∀ t ∈ l, t.live) :
    ∃ r, Rewire l r ∧ r.map Tour.mark=ys ∧ total Tour.odds r=total Tour.odds l ∧
      (l.flatMap Tour.ports).Perm (r.flatMap Tour.ports) := by
  induction s generalizing l with
  | stop => exact ⟨l,.stop _,sh,rfl,.refl _⟩
  | @merge xs ys mx my tail pe cx k _ ih =>
    rw [←sh] at pe
    obtain ⟨x,y,t,p,ex,ey,et⟩ := lift_two Tour.mark l pe
    have g : ∀ z ∈ x::y::t, z.live := fun _ hz => alive _ (p.mem_iff.mpr hz)
    have hx := g x (by simp)
    have hy := g y (by simp)
    have key : ∃ c, x.mark.hue.has c = true ∧ y.mark.hue.has c = true := by
      rw [ex,ey]
      simp [Hue.meet] at k
      rcases k with r|b
      · exact ⟨true,r⟩
      · exact ⟨false,b⟩
    obtain ⟨c,kx,ky⟩ := key
    obtain ⟨e,a,u,he⟩ := Tour.find hx kx
    obtain ⟨f,b,v,hf⟩ := Tour.find hy ky
    have same := he.trans hf.symm
    let z := swapTour x y e f a b
    have perm : (x.ports++y.ports).Perm z.ports := cross_perm u v same
    have live : ∀ w ∈ z::t, w.live := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|h
      · exact Shows.perm (Shows.add hx hy) perm
      · exact g _ (by simp [h])
    obtain ⟨r,w,m,o,hp⟩ := ih (z::t) (by simp [z,swapTour,ex,ey,et]) live
    refine ⟨r,.swap p (by rw [ex]; exact cx) u v same (by rw [ex,ey]; exact k) w,m,?_,?_⟩
    · rw [o,total_perm _ p]
      simp [z,swapTour,total,Int.add_assoc]
    · refine (flat_perm _ p).trans (List.Perm.trans ?_ hp)
      simp only [List.flatMap_cons,←List.append_assoc]
      exact perm.append_right _

end Bicolor.Routing
