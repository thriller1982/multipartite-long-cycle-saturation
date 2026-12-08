import LowerResidueTwoTightColors

namespace LongCyclePartite
namespace LowerPath

theorem block_neighbors_roster {k n : Nat}
    {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    {x : CoreV k n} {L : List (CoreV k n)} (nd : L.Nodup)
    (inside : ∀ y∈L, Induced G.adj A x y)
    (deg : degreeAt (edgeInsideList es A) x≤L.length) :
    ∀ y, Induced G.adj A x y → y∈L := by
  let E := edgeInsideList es A
  have loop : ∀ e∈E,e.1≠e.2 := by
    intro ⟨a,b⟩ m eq
    exact G.partite ((ex.2.2 a b).mpr (Or.inl (edge_inside_mem.mp m).1)) (congrArg Prod.fst eq)
  have mem : ∀ {y}, Induced G.adj A x y → y∈neighborsIn E x := by
    intro y e
    rcases (ex.2.2 x y).mp e.1 with h|h
    · exact mem_neighborsIn.mpr (Or.inl (edge_inside_mem.mpr ⟨h,e.2.1,e.2.2⟩))
    · exact mem_neighborsIn.mpr (Or.inr (edge_inside_mem.mpr ⟨h,e.2.2,e.2.1⟩))
  intro y e
  apply Classical.byContradiction
  intro bad
  have cap := sub_length_left_nodup (List.nodup_cons.mpr ⟨bad,nd⟩)
    (r:=neighborsIn E x) (fun {t} tm => by
      rcases List.mem_cons.mp tm with rfl|hm
      · exact mem e
      · exact mem (inside t hm))
  rw [←degree_eq_neighborsIn loop] at cap
  change (y::L).length≤degreeAt (edgeInsideList es A) x at cap
  simp only [List.length_cons] at cap
  omega

theorem pair_of_low_ends {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {z u v : CoreV k n}
    (lo : LowAt (Induced G.adj A) z) (zu : Induced G.adj A z u)
    (zv : Induced G.adj A z v) (ne : u≠v) : NeighborPair (Induced G.adj A) z u v := by
  obtain ⟨a,b,za,zb,cap⟩ := lo
  refine ⟨ne,?_⟩
  intro w e
  rcases neighbors_exhaust cap zu zv ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cap.2 w e
  · exact (cap.2 w e).symm

theorem tight_two_mixed_ports_impossible {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (no : doubleEdges G A es=[])
    (th : ell=2*(highListOf G A vs).length) (large : 4≤(highListOf G A vs).length)
    {w u v a b : CoreV k n}
    (wm : w∈highListOf G A vs) (um : u∈highListOf G A vs) (vm : v∈highListOf G A vs)
    (wu : Induced G.adj A w u) (wv : Induced G.adj A w v)
    (wa : Induced G.adj A w a) (wb : Induced G.adj A w b)
    (au : Induced G.adj A a u) (bv : Induced G.adj A b v)
    (al : LowAt (Induced G.adj A) a) (bl : LowAt (Induced G.adj A) b)
    (uv : u≠v) (ab : a≠b)
    (wd : degreeAt (edgeInsideList es A) w≤4)
    (ud : degreeAt (edgeInsideList es A) u≤3)
    (vd : degreeAt (edgeInsideList es A) v≤3) : False := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  let f := coreHigh G A
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have wf : f w=true := coreHigh_iff.mpr (mem_high_list.mp wm).2
  have uf : f u=true := coreHigh_iff.mpr (mem_high_list.mp um).2
  have vf : f v=true := coreHigh_iff.mpr (mem_high_list.mp vm).2
  have af : f a=false := (coreLow_iff wa.2.2).mpr al
  have bf : f b=false := (coreLow_iff wb.2.2).mpr bl
  have wu' : w≠u := fun e => G.partite wu.1 (congrArg Prod.fst e)
  have wv' : w≠v := fun e => G.partite wv.1 (congrArg Prod.fst e)
  have nlow {i j : CoreV k n} (h : f i=true) (l : f j=false) : i≠j :=
    fun e => Bool.noConfusion (h.symm.trans (e.symm ▸ l))
  have wcap := block_neighbors_roster (A:=A) ex
    (L:=[u,v,a,b]) (by simp [uv,ab,nlow uf af,nlow uf bf,nlow vf af,nlow vf bf])
    (x:=w) (by intro t m; simp at m; rcases m with rfl|rfl|rfl|rfl <;> assumption) (by simpa using wd)
  have lowCap {i j : CoreV k n} (iw : B i w) (pi : B j i)
      (jf : f j=false) (dd : degreeAt (edgeInsideList es A) i≤3) : ∃ r, ∀ t, B i t → f t=false → t≠j → t=r := by
    by_cases h : ∃ t, B i t ∧ f t=false ∧ t≠j
    · obtain ⟨r,ir,rl,rj⟩ := h
      have wr := nlow wf rl
      have nw := nlow wf jf
      have roster := block_neighbors_roster (A:=A) ex (L:=[w,j,r])
        (by simp [nw,wr,rj.symm]) (x:=i)
        (by intro t m; simp at m; rcases m with rfl|rfl|rfl
            · exact iw
            · exact sym pi
            · exact ir)
        (by simpa using dd)
      exact ⟨r,fun t it tl tj =>
        ((by simpa using roster t it : t=w ∨ t=j ∨ t=r).resolve_left (nlow wf tl).symm).resolve_left tj⟩
    · exact ⟨j,fun t it tl tj => False.elim (h ⟨t,it,tl,tj⟩)⟩
  obtain ⟨p,capU⟩ := lowCap (sym wu) au af ud
  obtain ⟨q,capV⟩ := lowCap (sym wv) bv bf vd
  have capA : ∀ t, B w t → f t=false → t≠a → t=b := by
    intro t wt tl ta
    have m : t=u ∨ t=v ∨ t=a ∨ t=b := by simpa using wcap t wt
    exact ((m.resolve_left (nlow uf tl).symm).resolve_left (nlow vf tl).symm).resolve_left ta
  have capB : ∀ t, B w t → f t=false → t≠b → t=a := by
    intro t wt tl tb
    have m : t=u ∨ t=v ∨ t=a ∨ t=b := by simpa using wcap t wt
    exact ((m.resolve_left (nlow uf tl).symm).resolve_left (nlow vf tl).symm).resolve_right tb
  have ca := @tight_midpoint_exhausts_colors _ _ _ _ sat _ bm _ vn all _ ex no th w u a b p
    (sym wa) au (pair_of_low_ends al (sym wa) au wu') wm um capA capU
  have cb := @tight_midpoint_exhausts_colors _ _ _ _ sat _ bm _ vn all _ ex no th w v b a q
    (sym wb) bv (pair_of_low_ends bl (sym wb) bv wv') wm vm capB capV
  have nd : X.Nodup := (inside_nd vn A).filter _
  obtain ⟨x,xm,xout⟩ := exists_outside_roster (r:=[w,u,v]) nd (by simp; exact large)
  have xw : x≠w := fun e => xout (by simp [e])
  have xu : x≠u := fun e => xout (by simp [e])
  have xv : x≠v := fun e => xout (by simp [e])
  have eq := (ca xm xw xu).symm.trans (cb xm xw xv)
  exact G.partite au.1 (eq.trans (cb um wu'.symm uv).symm)

#print axioms block_neighbors_roster
#print axioms pair_of_low_ends
#print axioms tight_two_mixed_ports_impossible
end LowerPath
end LongCyclePartite


