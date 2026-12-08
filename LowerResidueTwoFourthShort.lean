import LowerResidueTwoSingleLongVia

namespace LongCyclePartite
namespace LowerPath
open FlowerBase.InsertPath (picked)

namespace Skeleton

theorem single_long_fourth_forces_short {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)}
    (sat : saturated G ell) (el : 18≤ell) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (th : ell=2*(highListOf G A vs).length)
    {u r q v b c t : CoreV k n} (uv : Induced G.adj A u v)
    (rp : NeighborPair (Induced G.adj A) r u q) (qp : NeighborPair (Induced G.adj A) q r v)
    (rl : LowAt (Induced G.adj A) r) (ql : LowAt (Induced G.adj A) q)
    (um : u∈highListOf G A vs) (vm : v∈highListOf G A vs)
    (bm' : b∈highListOf G A vs) (cm : c∈highListOf G A vs)
    (cu : c≠u) (cv : c≠v) (cb : c≠b)
    (one : doubleEdges G A es=[(r,q)] ∨ doubleEdges G A es=[(q,r)])
    (vports : ∀ t,Contract (Induced G.adj A) (LowAt (Induced G.adj A)) v t → t=u ∨ t=b)
    (arm : Arm (Induced G.adj A) u c t)
    (cap : ∀ x,Induced G.adj A u x → x=v ∨ x=r ∨ x=b ∨ x=t) :
    c.1=v.1 ∧ t=c := by
  let B := Induced G.adj A
  let f := coreHigh G A
  let X := highListOf G A vs
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have uh := (mem_high_list.mp um).2
  have vh := (mem_high_list.mp vm).2
  have ch := (mem_high_list.mp cm).2
  have bf : f b=true := coreHigh_iff.mpr (mem_high_list.mp bm').2
  have vf : f v=true := coreHigh_iff.mpr vh
  have uf : f u=true := coreHigh_iff.mpr uh
  have cr : c≠r := fun e=>ch.2 (e.symm ▸ rl)
  have uvNe : u≠v := fun e => G.partite uv.1 (congrArg Prod.fst e)
  have oneN : (doubleEdges G A es).length=1 := by rcases one with h|h <;> simp [h]
  have route {p i} (zero : countDirect f p=0)
      (step : Contract (fun a b => picked p a b=true ∧ B a b) (fun z => f z=false) u i) :
      i=v ∨ i=c := by
    have ih : f i=true := by
      cases k : f i
      · exact False.elim (step.2.1 k)
      · rfl
    have ir : ¬LowAt B i := (coreHigh_iff.mp ih).2
    have iu : i≠u := step.2.2.1.symm
    rcases step.2.2.2 with e|⟨s,sl,us,si⟩|⟨s,z,sl,zl,us,sz,zi⟩
    · exact False.elim (no_picked_direct_at_zero zero uf ih e.1)
    · have sl' := (coreLow_iff us.2.2.2).mp sl
      rcases cap s us.2 with rfl|rfl|rfl|rfl
      · exact False.elim (Bool.noConfusion (sl.symm.trans vf))
      · exact False.elim ((rp.2 i si.2).elim iu (fun e=> ir (e.symm ▸ ql)))
      · exact False.elim (Bool.noConfusion (sl.symm.trans bf))
      · rcases arm with ⟨e,_⟩|⟨_,_,_,pair⟩
        · exact False.elim (ch.2 (e ▸ sl'))
        · exact Or.inr ((pair.2 i si.2).resolve_left iu)
    · have sl' := (coreLow_iff sz.2.2.1).mp sl
      have zl' := (coreLow_iff sz.2.2.2).mp zl
      rcases unique_low_low_pair ex one sz.2 sl' zl' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ((qp.2 i zi.2).resolve_left (fun e=>ir (e.symm ▸ rl)))
      · exact False.elim ((qp.2 u (sym us.2)).elim (fun e=>uh.2 (e.symm ▸ rl)) uvNe)
  have color : c.1=v.1 := by
    apply Classical.byContradiction
    intro dif
    have miss : ¬G.adj v c := fun e =>
      (vports c ⟨vh.2,ch.2,cv.symm,Or.inl ⟨e,vh.1,ch.1⟩⟩).elim cu cb
    obtain ⟨p,pn,_,_,_,_,zero,cover,_,old,ph,pt⟩ :=
      single_long_old_witness sat el bm vn all ex big th oneN vm cm (fun e=>dif e.symm) miss
    let q := p.filter f
    have qn : q.Nodup := pn.filter _
    have nd : X.Nodup := (inside_nd vn A).filter _
    have symQ : ∀ {x y}, (picked p x y=true ∧ B x y) → (picked p y x=true ∧ B y x) :=
      fun e => ⟨path_picked_symmetric e.1,sym e.2⟩
    have m := forced_three_vertex_path qn ph pt cv.symm (cover u um) uvNe cu.symm
      (fun i sel => route zero (path_picked_adjacency (contract_symm @symQ) old sel))
    have s1 := sub_length_left_nodup qn (fun {z} hit=>m z hit)
    have s2 := sub_length_left_nodup nd (fun {z} ord=>cover z ord)
    change X.length≤q.length at s2
    change q.length≤3 at s1
    change ell=2*X.length at th
    omega
  refine ⟨color,?_⟩
  rcases arm with ⟨e,_⟩|⟨_,ut,tc,pair⟩
  · exact e
  · have direct : G.adj u c := by
      apply Classical.byContradiction
      intro miss
      exact G.partite uv.1 ((degree_two_pair_same_part_in @sym (fun e => e.1) sat (by omega) ut tc miss pair
        (maximal_robust_captures G.symmetric bm uh.1 ch.1)).trans color)
    have loc := cap c ⟨direct,uh.1,ch.1⟩
    exact (((loc.resolve_left cv).resolve_left cr).resolve_left cb).symm

#print axioms single_long_fourth_forces_short
end Skeleton
end LowerPath
end LongCyclePartite

