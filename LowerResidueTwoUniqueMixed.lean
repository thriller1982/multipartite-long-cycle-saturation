import LowerResidueTwoDoubleMixed

namespace LongCyclePartite
namespace LowerPath

theorem low_cap_of_direct_cubic {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    {i w j : CoreV k n} (iw : Induced G.adj A i w) (ij : Induced G.adj A i j)
    (wf : coreHigh G A w=true) (jf : coreHigh G A j=false)
    (dd : degreeAt (edgeInsideList es A) i≤3) :
    ∃ r, ∀ t, Induced G.adj A i t → coreHigh G A t=false → t≠j → t=r := by
  have nlow {i j : CoreV k n} (h : coreHigh G A i=true) (l : coreHigh G A j=false) : i≠j :=
    fun e => Bool.noConfusion (h.symm.trans (e.symm ▸ l))
  by_cases h : ∃ t, Induced G.adj A i t ∧ coreHigh G A t=false ∧ t≠j
  · obtain ⟨r,ir,rl,rj⟩ := h
    have roster := block_neighbors_roster (A:=A) ex (L:=[w,j,r])
      (by simp [nlow wf jf,nlow wf rl,rj.symm]) (x:=i)
      (by intro t m; simp at m; rcases m with rfl|rfl|rfl <;> assumption)
      (by simpa using dd)
    exact ⟨r,fun t it tl tj =>
      ((by simpa using roster t it : t=w ∨ t=j ∨ t=r).resolve_left (nlow wf tl).symm).resolve_left tj⟩
  · exact ⟨j,fun t it tl tj => False.elim (h ⟨t,it,tl,tj⟩)⟩

theorem nonspecial_via_same_color {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 4≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) {z : CoreV k n}
    (only : ∀ {u m v}, Induced G.adj A u m → Induced G.adj A m v →
      Induced G.adj A u v → LowAt (Induced G.adj A) m →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → m=z)
    {a b : CoreV k n}
    (ah : coreHigh G A a=true) (bh : coreHigh G A b=true)
    (ab : ProperVia (Induced G.adj A) (coreHigh G A) z a b) : a.1=b.1 := by
  obtain ⟨⟨m,ml,mz,am,mb⟩,ne⟩ := ab
  have low := (coreLow_iff am.2.2).mp ml
  have sym : ∀ {a b}, Induced G.adj A a b → Induced G.adj A b a :=
    fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have pair : NeighborPair (Induced G.adj A) m a b := by
    obtain ⟨p,q,mp,mq,cap⟩ := low
    refine ⟨ne,?_⟩
    intro w mw
    rcases neighbors_exhaust cap (sym am) mb ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cap.2 w mw
    · exact (cap.2 w mw).symm
  have miss : ¬G.adj a b := fun e =>
    mz (only am mb ⟨e,am.2.1,mb.2.2⟩ low (coreHigh_iff.mp ah).2 (coreHigh_iff.mp bh).2)
  exact degree_two_pair_same_part_in @sym (fun e => e.1) sat el am mb miss pair
    (maximal_robust_captures G.symmetric bm am.2.1 mb.2.2)

theorem tight_has_projected_hamilton {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (no : doubleEdges G A es=[])
    (th : ell=2*(highListOf G A vs).length) (big : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (low : ∃ y,y∈lowList G A vs) :
    ∃ y q, q.Nodup ∧ chain (ProperVia (Induced G.adj A) (coreHigh G A) y) q ∧
      ∀ x, x∈q ↔ x∈highListOf G A vs := by
  obtain ⟨x,xm,y,ym,d,noE⟩ := core_high_low_missing_exists bm vn all big five low
  have yl := (mem_low_list.mp ym).2
  obtain ⟨q,b,nd,h,t,c,by',mem⟩ := tight_missing_projects_hamilton sat bm vn all th ex no
    (coreHigh_iff.mpr (mem_high_list.mp xm).2) yl.1 yl.2 d noE
  exact ⟨y,q,nd,c,mem⟩

theorem tight_unique_mixed_impossible {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 18≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (no : doubleEdges G A es=[])
    (th : ell=2*(highListOf G A vs).length) (big : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length)
    {w u z : CoreV k n}
    (wm : w∈highListOf G A vs) (um : u∈highListOf G A vs)
    (wu : Induced G.adj A w u) (wz : Induced G.adj A w z) (zu : Induced G.adj A z u)
    (zl : LowAt (Induced G.adj A) z)
    (ud : degreeAt (edgeInsideList es A) u≤3)
    (only : ∀ {i m j}, Induced G.adj A i m → Induced G.adj A m j →
      Induced G.adj A i j → LowAt (Induced G.adj A) m →
      ¬LowAt (Induced G.adj A) i → ¬LowAt (Induced G.adj A) j → m=z) : False := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  let f := coreHigh G A
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have wf : f w=true := coreHigh_iff.mpr (mem_high_list.mp wm).2
  have uf : f u=true := coreHigh_iff.mpr (mem_high_list.mp um).2
  have zf : f z=false := (coreLow_iff wz.2.2).mpr zl
  have wune : w≠u := fun e => G.partite wu.1 (congrArg Prod.fst e)
  have pair := pair_of_low_ends zl (sym wz) zu wune
  obtain ⟨r,capU⟩ := low_cap_of_direct_cubic ex (sym wu) (sym zu) wf zf ud
  by_cases avail : ∃ a, B w a ∧ f a=false ∧ a≠z
  · obtain ⟨a,wa,af,az⟩ := avail
    have lo := (coreLow_iff wa.2.2).mp af
    obtain ⟨x,ax,pairA⟩ := low_spec lo (sym wa)
    have ahx : ¬LowAt B x := fun low => no_edge_between_lows ex no ax lo low
    have xf : f x=true := coreHigh_iff.mpr ⟨ax.2.2,ahx⟩
    have xw : x≠w := pairA.1.symm
    have xwColor := nonspecial_via_same_color sat (by omega) bm @only wf xf
      ⟨⟨a,af,az,wa,ax⟩,pairA.1⟩
    have xu : x≠u := fun e => G.partite wu.1 (xwColor.trans (congrArg Prod.fst e))
    have xz : x.1≠z.1 := fun eq => G.partite wz.1 (xwColor.trans eq)
    have miss : ¬G.adj x z := fun e => (pair.2 x ⟨G.symmetric e,wz.2.2,ax.2.2⟩).elim xw xu
    obtain ⟨p,last,nd,h,t,c,bz,mem⟩ := tight_missing_projects_hamilton sat bm vn all th ex no xf
      wz.2.2 zl xz miss
    have rs : ∀ {a b}, ProperVia B f z a b → ProperVia B f z b a := proper_via_symm @sym
    have xm : x∈X := mem_high_list.mpr ⟨all x,ax.2.2,ahx⟩
    have walk := walk_between_members @rs c (fun i ht => (mem i).mp ht)
      ((mem x).mpr xm) ((mem u).mpr um)
    obtain ⟨i,j,step,ic,jc,im,jm⟩ := walk_crosses (A:=fun t => t.1=w.1) walk xwColor.symm
      (fun eq => G.partite wu.1 eq.symm)
    exact jc ((nonspecial_via_same_color sat (by omega) bm @only
      (coreHigh_iff.mpr (mem_high_list.mp im).2) (coreHigh_iff.mpr (mem_high_list.mp jm).2)
      step).symm.trans ic)
  · have capW : ∀ t, B w t → f t=false → t≠z → t=z :=
      fun t wt tl tz => False.elim (avail ⟨t,wt,tl,tz⟩)
    have outside {x : CoreV k n} (xm : x∈X) (xw : x≠w) (xu : x≠u) : x.1=z.1 :=
      tight_midpoint_exhausts_colors sat bm vn all ex no th (sym wz) zu pair wm um capW capU xm xw xu
    have low : ∃ t,t∈lowList G A vs := ⟨z,mem_low_list.mpr ⟨all z,wz.2.2,zl⟩⟩
    obtain ⟨y,p,nd,c,mem⟩ := tight_has_projected_hamilton sat bm vn all ex no th big five low
    have xn : X.Nodup := (inside_nd vn A).filter _
    obtain ⟨b,bm',bn⟩ := exists_outside_roster (r:=[w,u]) xn (by change 2 < (highListOf G A vs).length; omega)
    have rs : ∀ {a b}, ProperVia B f y a b → ProperVia B f y b a := proper_via_symm @sym
    have walk := walk_between_members @rs c (fun i ht => (mem i).mp ht) ((mem w).mpr wm) ((mem b).mpr bm')
    obtain ⟨i,j,step,ic,jc,im,jm⟩ := walk_crosses (A:=fun t => t=w ∨ t=u) walk (Or.inl rfl)
      (fun eq => eq.elim (fun e => bn (by simp [e])) (fun e => bn (by simp [e])))
    have mNe : ∀ m, B i m → B m j → m≠z := by
      intro m ed mj eq
      subst m
      exact jc (pair.2 j mj)
    have new : ProperVia B f z i j := by
      obtain ⟨⟨m,ml,_,im,mj⟩,ne⟩ := step
      exact ⟨⟨m,ml,mNe m im mj,im,mj⟩,ne⟩
    have same := nonspecial_via_same_color sat (by omega) bm @only
      (coreHigh_iff.mpr (mem_high_list.mp im).2) (coreHigh_iff.mpr (mem_high_list.mp jm).2) new
    have jz := outside jm (fun e => jc (Or.inl e)) (fun e => jc (Or.inr e))
    rcases ic with rfl|rfl
    · exact G.partite wz.1 (same.trans jz)
    · exact G.partite zu.1 (same.trans jz).symm

#print axioms low_cap_of_direct_cubic
#print axioms nonspecial_via_same_color
#print axioms tight_has_projected_hamilton
#print axioms tight_unique_mixed_impossible
end LowerPath
end LongCyclePartite


