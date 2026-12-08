import LowerResidueTwoCubicMixed

namespace LongCyclePartite
namespace LowerPath

private theorem residue_via_short_arm_dest {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {u z v c a y : CoreV k n} (hv : coreHigh G A v=true)
    (cap : ∀ y, Induced G.adj A u y → y=v ∨ y=z ∨ y=c)
    (arm : Arm (Induced G.adj A) u a c)
    (ha : coreHigh G A a=true)
    (h : ProperVia (Induced G.adj A) (coreHigh G A) z u y) : y=a := by
  obtain ⟨⟨b,blo,bz,ub,by'⟩,ne⟩ := h
  have cv := (cap b ub).resolve_left (fun e => Bool.noConfusion (blo.symm.trans (e.symm ▸ hv)))
  have bc := cv.resolve_left bz
  subst b
  rcases arm with ⟨eq,_⟩|⟨_,_,_,hp⟩
  · exact False.elim (Bool.noConfusion (blo.symm.trans (eq.symm ▸ ha)))
  · exact (hp.2 _ by').resolve_left ne.symm

theorem residue_tight_mixed_has_noncubic_endpoint {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 18≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (hasLow : ∃ t, t∈lowList G A vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (Q : Skeleton G A vs es) (no : doubleEdges G A es=[])
    (th : ell=2*(highListOf G A vs).length)
    {u z v : CoreV k n}
    (uz : Induced G.adj A u z) (zv : Induced G.adj A z v)
    (uv : Induced G.adj A u v) (lz : LowAt (Induced G.adj A) z)
    (hu : ¬ LowAt (Induced G.adj A) u) (hv : ¬ LowAt (Induced G.adj A) v)
    (du3 : Q.jointDegree u=3) (dv3 : Q.jointDegree v=3) : False := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  let flag := coreHigh G A
  have five' : 5≤X.length := five
  have xnd : X.Nodup := (inside_nd vn _).filter _
  have small : 5≤(insideList vs A).length := size
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have uvn : u≠v := fun e => G.partite uv.1 (congrArg Prod.fst e)
  have uX : u∈X := mem_high_list.mpr ⟨all u,uz.2.1,hu⟩
  have vX : v∈X := mem_high_list.mpr ⟨all v,zv.2.2,hv⟩
  have uf : flag u=true := coreHigh_iff.mpr ⟨uz.2.1,hu⟩
  have vf : flag v=true := coreHigh_iff.mpr ⟨zv.2.2,hv⟩
  have zpair : NeighborPair B z u v := by
    obtain ⟨a,b,za,zb,cap⟩ := lz
    refine ⟨uvn,?_⟩
    intro w e
    rcases neighbors_exhaust cap (sym uz) zv uvn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cap.2 w e
    · exact (cap.2 w e).symm
  have m2 := Q.simple_min_two sat (by omega) bm vn small five
  have atSlot {x : CoreV k n} (xm : x∈X) (deg : Q.jointDegree x=3)
      (p : 1≤degreeAt Q.extraEdges x) :
      degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=1 := by
    have h := m2 x xm
    unfold Skeleton.jointDegree at deg
    omega
  obtain ⟨u0,v0⟩ := mixed_bundle_positive Q no uz zv uv lz hu hv
  obtain ⟨us,up⟩ := atSlot uX du3 u0
  obtain ⟨vv,vp⟩ := atSlot vX dv3 v0
  obtain ⟨a,c,au,av,aa,ah,cv,cz,uc,Ua,capU⟩ := short_mixed_arm sat (by omega) bm vn all small five exactE
    Q no uz zv uv lz hu hv us up
  obtain ⟨b,d,bv,bu,ba,bh,du,dz,vd,Vb,capV⟩ := short_mixed_arm sat (by omega) bm vn all small five exactE
    Q no (sym zv) (sym uz) (sym uv) lz hv hu vv vp
  have af : flag a=true := coreHigh_iff.mpr ⟨aa,ah⟩
  have bf : flag b=true := coreHigh_iff.mpr ⟨ba,bh⟩
  have otherColor : ∀ x∈X, x≠u → x≠v → x.1=z.1 := by
    intro x xm nu nv
    apply Classical.byContradiction
    intro diff
    have xA := (mem_high_list.mp xm).2
    have noX : ¬G.adj x z := by
      intro e
      exact (zpair.2 x ⟨G.symmetric e,uz.2.2,xA.1⟩).elim nu nv
    obtain ⟨q,last,nd,h,t,ch,ez,mq⟩ := tight_missing_projects_hamilton sat bm vn all th exactE no
      (coreHigh_iff.mpr xA) uz.2.2 lz diff noX
    have rs : ∀ {a b}, ProperVia B flag z a b → ProperVia B flag z b a := proper_via_symm @sym
    by_cases lu : u=last
    · obtain ⟨p,r,_,_,hp,hr,ne⟩ := internal_neighbors @rs nd ch h t ((mq v).mpr vX)
        nv.symm (fun e => uvn (lu.trans e.symm))
      exact ne ((residue_via_short_arm_dest uf capV Vb bf hp).trans (residue_via_short_arm_dest uf capV Vb bf hr).symm)
    · obtain ⟨p,r,_,_,hp,hr,ne⟩ := internal_neighbors @rs nd ch h t ((mq u).mpr uX) nu.symm lu
      exact ne ((residue_via_short_arm_dest vf capU Ua af hp).trans (residue_via_short_arm_dest vf capU Ua af hr).symm)
  have aX : a∈X := mem_high_list.mpr ⟨all a,aa,ah⟩
  have bX : b∈X := mem_high_list.mpr ⟨all b,ba,bh⟩
  have ac := cross_old_arm_root sat (by omega) bm capU Ua av
    (fun h => ah (h.symm ▸ lz))
    (fun h => G.partite uz.1 (h.trans (otherColor a aX au av)))
  have bd := cross_old_arm_root sat (by omega) bm capV Vb bu
    (fun h => bh (h.symm ▸ lz))
    (fun h => G.partite zv.1 ((otherColor b bX bu bv).symm.trans h.symm))
  obtain ⟨x,xm,y,ym,xy,missing⟩ := core_high_low_missing_exists bm vn all small five hasLow
  obtain ⟨q,last,nd,h,t,ch,ez,mq⟩ := tight_missing_projects_hamilton sat bm vn all th exactE no
    (coreHigh_iff.mpr (mem_high_list.mp xm).2) (mem_low_list.mp ym).2.1 (mem_low_list.mp ym).2.2 xy missing
  have rs : ∀ {a b}, ProperVia B flag y a b → ProperVia B flag y b a := proper_via_symm @sym
  have road := walk_between_members @rs ch (fun z hz => hz) ((mq u).mpr uX) ((mq a).mpr aX)
  have outside : ¬(a=u ∨ a=v) := fun h => h.elim au av
  obtain ⟨m,n,mn,inside,out,_,_⟩ := walk_crosses (A:=fun t => t=u ∨ t=v) road (Or.inl rfl) outside
  obtain ⟨⟨p,plo,avoid,mp,pn⟩,ne⟩ := mn
  rcases inside with rfl|rfl
  · have pz : p=z := (capU p mp).elim
      (fun e => False.elim (Bool.noConfusion (plo.symm.trans (e.symm ▸ vf))))
      (fun e => e.resolve_right (fun h => Bool.noConfusion (plo.symm.trans (h.symm ▸ ac ▸ af))))
    subst p
    exact out (zpair.2 n pn)
  · have pz : p=z := (capV p mp).elim
      (fun e => False.elim (Bool.noConfusion (plo.symm.trans (e.symm ▸ uf))))
      (fun e => e.resolve_right (fun h => Bool.noConfusion (plo.symm.trans (h.symm ▸ bd ▸ bf))))
    subst p
    exact out (zpair.2 n pn)


#print axioms residue_tight_mixed_has_noncubic_endpoint
end LowerPath
end LongCyclePartite

