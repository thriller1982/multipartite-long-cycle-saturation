import LowerResidueTwoBipartiteEnd

namespace LongCyclePartite
namespace LowerPath
open FlowerBase.InsertPath (picked)
namespace Skeleton

theorem single_long_cubic_port {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    {e : CoreV k n×CoreV k n} (em : e∈doubleEdges G A es)
    {v u z w : CoreV k n} (vz : Induced G.adj A v z) (zw : Induced G.adj A z w)
    (wu : Induced G.adj A w u) (vu : Induced G.adj A v u)
    (zl : LowAt (Induced G.adj A) z) (wl : LowAt (Induced G.adj A) w)
    (vh : ¬LowAt (Induced G.adj A) v) (uh : ¬LowAt (Induced G.adj A) u)
    (same : EdgeEq v u (Q.get (.double e)).pair) (cubic : Q.jointDegree v=3) :
    ∃ b l, b≠v ∧ b≠u ∧ A b ∧ ¬LowAt (Induced G.adj A) b ∧
      l≠u ∧ l≠z ∧ Induced G.adj A v l ∧ Arm (Induced G.adj A) v b l ∧
      (∀ t,Induced G.adj A v t → t=u ∨ t=z ∨ t=l) ∧ degreeAt Q.simpleEdges v=2 := by
  have fm := Q.doubleIn e.1 e.2 em
  have jv : v=(Q.get (.double e)).a ∨ v=(Q.get (.double e)).b :=
    same.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have vp := Q.touches_gives_positive fm jv
  have vm : v∈highListOf G A vs := mem_high_list.mpr ⟨all _,vz.2.1,vh⟩
  have vsd := Q.simple_min_two sat (by omega) bm vn big five v vm
  unfold jointDegree at cubic
  have v2 : degreeAt Q.simpleEdges v=2 := by omega
  obtain ⟨b,l,bv,bu,ba,bh,lu,lz,vl,arm,cap⟩ :=
    bad_end_arm sat (by omega) bm vn all big five ex Q vz zw wu vu zl wl vh uh fm same v2 (by omega)
  exact ⟨b,l,bv,bu,ba,bh,lu,lz,vl,arm,cap,v2⟩

end Skeleton

theorem cubic_direct_exit_forces_cross_complete {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 18≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (th : ell=2*(highListOf G A vs).length)
    (one : (doubleEdges G A es).length=1)
    {v u b q : CoreV k n} (vm : v∈highListOf G A vs)
    (uf : coreHigh G A u=true) (bf : coreHigh G A b=true)
    (cap : ∀ t,Induced G.adj A v t → t=u ∨ t=q ∨ t=b) :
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
    rcases cap a adj with rfl|rfl|rfl
    · exact False.elim (no_picked_direct_at_zero cost vf uf pick)
    · rfl
    · exact False.elim (no_picked_direct_at_zero cost vf bf pick)
  exact ne ((aye va.2 va.1).trans (aye vb.2 vb.1).symm)
#print axioms Skeleton.single_long_cubic_port
#print axioms cubic_direct_exit_forces_cross_complete
end LowerPath
end LongCyclePartite

