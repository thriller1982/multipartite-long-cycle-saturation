import LowerResidueTwoFourthShort

namespace LongCyclePartite
namespace LowerPath
open FlowerBase.InsertPath (picked)

theorem one_low_exit_forces_cross_complete {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 18≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (th : ell=2*(highListOf G A vs).length)
    (one : (doubleEdges G A es).length=1)
    {v q : CoreV k n} (vm : v∈highListOf G A vs)
    (only : ∀ t,Induced G.adj A v t → LowAt (Induced G.adj A) t → t=q) :
    ∀ x∈highListOf G A vs, ∀ y∈highListOf G A vs, x≠v → y≠v → x.1≠y.1 → G.adj x y := by
  intro x xm y ym xv yv diff
  apply Classical.byContradiction
  intro miss
  obtain ⟨p,pn,pc,ph,pt,_,cost,cover,_,_⟩ :=
    single_long_old_witness sat el bm vn all ex big th one xm ym diff miss
  have vf := coreHigh_iff.mpr (mem_high_list.mp vm).2
  have vp := (List.mem_filter.mp (cover v vm)).1
  have sym : ∀ {i j}, Induced G.adj A i j → Induced G.adj A j i :=
    fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have pickedC : chain (fun a b => picked p a b=true ∧ Induced G.adj A a b) p := by
    apply FlowerBase.chain_from_steps p
    intro a ha
    rcases a with ⟨u,v⟩
    exact ⟨FlowerBase.InsertPath.picked_iff.mpr (Or.inl ha),FlowerBase.InsertPath.steps_chain pc ha⟩
  have ps {i j} (e : picked p i j=true ∧ Induced G.adj A i j) :
      picked p j i=true ∧ Induced G.adj A j i := ⟨path_picked_symmetric e.1,sym e.2⟩
  obtain ⟨a,b',_,_,va,vb,ne⟩ := internal_neighbors @ps pn pickedC ph pt vp xv.symm yv.symm
  have aye {a} (adj : Induced G.adj A v a) (pick : picked p v a=true) : a=q := by
    by_cases l : LowAt (Induced G.adj A) a
    · exact only a adj l
    · exact False.elim (no_picked_direct_at_zero cost vf (coreHigh_iff.mpr ⟨adj.2.2,l⟩) pick)
  exact ne ((aye va.2 va.1).trans (aye vb.2 vb.1).symm)

namespace Skeleton

theorem single_long_quartic_singleton_impossible {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (hk : 3≤k) (hn : 0<n)
    (bm : MaximalRobust G.adj A) (has : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (th : ell=2*(highListOf G A vs).length)
    (rank : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length)
    (sum : ((highListOf G A vs).map (fun x=>Q.jointDegree x-3)).sum=1)
    {u r q v : CoreV k n}
    (ur : Induced G.adj A u r) (rq : Induced G.adj A r q)
    (qv : Induced G.adj A q v) (uv : Induced G.adj A u v)
    (rl : LowAt (Induced G.adj A) r) (ql : LowAt (Induced G.adj A) q)
    (uh : coreHigh G A u=true) (vh : coreHigh G A v=true)
    (rp : NeighborPair (Induced G.adj A) r u q) (qp : NeighborPair (Induced G.adj A) q r v)
    (one : doubleEdges G A es=[(r,q)] ∨ doubleEdges G A es=[(q,r)])
    (u4 : Q.jointDegree u=4)
    (only : ∀ t,Induced G.adj A u t → LowAt (Induced G.adj A) t → t=r) : False := by
  let X := highListOf G A vs
  let L := X.erase u
  have nd : X.Nodup := (inside_nd vn A).filter _
  have um : u∈X := mem_high_list.mpr ⟨all _,ur.2.1,(coreHigh_iff.mp uh).2⟩
  have vm : v∈X := mem_high_list.mpr ⟨all _,qv.2.2,(coreHigh_iff.mp vh).2⟩
  have vu : v≠u := fun e => G.partite uv.1 (congrArg Prod.fst e.symm)
  have vL : v∈L := (List.mem_erase_of_ne vu).mpr vm
  have len : 9≤X.length := by change ell=2*X.length at th; omega
  have l8 : 8≤L.length := by change 8≤(X.erase u).length; rw [List.length_erase_of_mem um]; omega
  have oneN : (doubleEdges G A es).length=1 := by rcases one with h|h <;> simp [h]
  have c0 := one_low_exit_forces_cross_complete sat el bm vn all ex big th oneN um only
  have old {x} (xm : x∈L) : x∈X := List.mem_of_mem_erase xm
  have off {x} (xm : x∈L) : x≠u := fun e => (List.Nodup.not_mem_erase nd) (e ▸ xm)
  have comp : ∀ x∈L,∀ y∈L,x.1≠y.1 → G.adj x y :=
    fun x xm y ym d => c0 x (old xm) y (old ym) (off xm) (off ym) d
  have cub {x} (xm : x∈X) (xu : x≠u) : Q.jointDegree x=3 :=
    Q.defect_one_four_degree_others_cubic bm vn ex big sum um u4 xm xu
  have upper : ∀ x∈L,Q.jointDegree x≤4 := by
    intro x xm
    rw [cub (old xm) (off xm)]
    decide
  have mono := Q.old_roster_mono_of_cross_complete (nd.erase _) l8 (fun _ m => old m)
    comp upper vL (cub vm vu)
  have rest (x : CoreV k n) (xf : coreHigh G A x=true) (xu : x≠u) : x.1=v.1 := by
    have xO := (coreHigh_iff.mp xf)
    exact mono x ((List.mem_erase_of_ne xu).mpr (mem_high_list.mpr ⟨all _,xO.1,xO.2⟩))
  have cubActual (x : CoreV k n) (xf : coreHigh G A x=true) (xu : x≠u) :
      degreeAt (edgeInsideList es A) x=3 := by
    have xO := (coreHigh_iff.mp xf)
    have xm := mem_high_list.mpr ⟨all _,xO.1,xO.2⟩
    exact (Q.degreeAdd x xm).trans (cub xm xu)
  exact residue_singleton_old_finishes sat el ⟨_,th⟩ hk hn bm has vn all ex rank uh cubActual
    ur rq qv uv rl ql uh vh rp qp one rest only

#print axioms single_long_quartic_singleton_impossible
end Skeleton
#print axioms one_low_exit_forces_cross_complete
end LowerPath
end LongCyclePartite

