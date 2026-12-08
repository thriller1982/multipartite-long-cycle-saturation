import LowerResidueTwoTightMixed

namespace LongCyclePartite
namespace LowerPath

theorem via_of_low_cap {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {u z r x y : CoreV k n}
    (cap : ∀ w, Induced G.adj A u w → coreHigh G A w=false → w≠z → w=r)
    (a : ProperVia (Induced G.adj A) (coreHigh G A) z u x)
    (b : ProperVia (Induced G.adj A) (coreHigh G A) z u y) : x=y := by
  obtain ⟨⟨i,il,iz,ui,ia⟩,ua⟩ := a
  obtain ⟨⟨j,jl,jz,uj,jb⟩,ub⟩ := b
  have ij : i=j := (cap i ui il iz).trans (cap j uj jl jz).symm
  subst j
  obtain ⟨i1,i2,ix,iy,p⟩ := (coreLow_iff ui.2.2).mp il
  have iu : Induced G.adj A i u := ⟨G.symmetric ui.1,ui.2.2,ui.2.1⟩
  have aq : NeighborPair (Induced G.adj A) i u x := by
    refine ⟨ua,?_⟩
    intro t it
    rcases neighbors_exhaust p iu ia ua with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p.2 t it
    · exact (p.2 t it).symm
  exact ((aq.2 y jb).resolve_left ub.symm).symm

theorem tight_midpoint_exhausts_colors {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (no : doubleEdges G A es=[])
    (th : ell=2*(highListOf G A vs).length)
    {u v z r t : CoreV k n}
    (zu : Induced G.adj A z u) (zv : Induced G.adj A z v)
    (pair : NeighborPair (Induced G.adj A) z u v)
    (um : u∈highListOf G A vs) (vm : v∈highListOf G A vs)
    (capU : ∀ w, Induced G.adj A u w → coreHigh G A w=false → w≠z → w=r)
    (capV : ∀ w, Induced G.adj A v w → coreHigh G A w=false → w≠z → w=t)
    {x : CoreV k n} (xm : x∈highListOf G A vs) (xu : x≠u) (xv : x≠v) :
    x.1=z.1 := by
  apply Classical.byContradiction
  intro diff
  have xA := (mem_high_list.mp xm).2
  have noX : ¬G.adj x z := fun e => (pair.2 x ⟨G.symmetric e,zu.2.1,xA.1⟩).elim xu xv
  have sym : ∀ {a b}, Induced G.adj A a b → Induced G.adj A b a :=
    fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have lo : LowAt (Induced G.adj A) z := ⟨u,v,zu,zv,pair⟩
  obtain ⟨q,last,nd,h,l,c,_,mem⟩ := tight_missing_projects_hamilton sat bm vn all th ex no
    (coreHigh_iff.mpr xA) zu.2.1 lo diff noX
  have rs : ∀ {a b}, ProperVia (Induced G.adj A) (coreHigh G A) z a b → ProperVia (Induced G.adj A) (coreHigh G A) z b a := proper_via_symm @sym
  by_cases eq : u=last
  · obtain ⟨p,r,_,_,hp,hr,ne⟩ := internal_neighbors @rs nd c h l ((mem v).mpr vm)
      xv.symm (fun e => pair.1 (eq.trans e.symm))
    exact ne (via_of_low_cap capV hp hr)
  · obtain ⟨p,r,_,_,hp,hr,ne⟩ := internal_neighbors @rs nd c h l ((mem u).mpr um) xu.symm eq
    exact ne (via_of_low_cap capU hp hr)

theorem no_mixed_via_same_color {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 4≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    (nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v →
      Induced G.adj A u v → LowAt (Induced G.adj A) z →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False)
    {a b z : CoreV k n}
    (ah : coreHigh G A a=true) (bh : coreHigh G A b=true)
    (ab : ProperVia (Induced G.adj A) (coreHigh G A) z a b) : a.1=b.1 := by
  obtain ⟨⟨m,ml,_,am,mb⟩,ne⟩ := ab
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
    nomix am mb ⟨e,am.2.1,mb.2.2⟩ low (coreHigh_iff.mp ah).2 (coreHigh_iff.mp bh).2
  exact degree_two_pair_same_part_in @sym (fun e => e.1) sat el am mb miss pair
    (maximal_robust_captures G.symmetric bm am.2.1 mb.2.2)

#print axioms via_of_low_cap
#print axioms tight_midpoint_exhausts_colors
#print axioms no_mixed_via_same_color
end LowerPath
end LongCyclePartite


