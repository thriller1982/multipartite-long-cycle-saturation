import FlowerPQGlobal

namespace LongCyclePartite.FlowerBase

private theorem to_omit_two {m : Nat} (hm : 5≤m) (i j : Fin (6*m)) {x y : Fin (4*m)}
    (z : modelAdj m x y ∧
      avoidPairs (globalForbid (.edge i)++globalForbid (.edge j)) x y) :
    TwinTransfer.omitTwo (flowerBase hm) i j x y := by
  obtain ⟨e,ed⟩ := adjacency_to_flower_edge hm z.1
  refine ⟨e,⟨?_,?_⟩,ed⟩
  · intro ea; subst e
    exact z.2 _ (by simp [globalForbid]) ed
  · intro ea; subst e
    exact z.2 _ (by simp [globalForbid]) ed

private theorem to_omit_one {m : Nat} (hm : 5≤m) (i : Fin (6*m)) (u : Fin (4*m)) {x y : Fin (4*m)}
    (z : modelAdj m x y ∧
      avoidPairs (globalForbid (.point u)++globalForbid (.edge i)) x y) :
    TwinTransfer.omitOne (flowerBase hm) i x y := by
  obtain ⟨e,ed⟩ := adjacency_to_flower_edge hm z.1
  refine ⟨e,?_,ed⟩
  intro ea; subst e
  exact z.2 _ (by simp [globalForbid]) ed

private theorem end_iff {m : Nat} (hm : 5≤m) (i : Fin (6*m)) (x : Fin (4*m)) :
    x∈globalEnds (.edge i) ↔ TwinTransfer.on (flowerBase hm) i x := by
  simp [globalEnds,TwinTransfer.on,flowerBase]

theorem flower_two_edges {m : Nat} (hm : 5≤m) (odd : m%2=1) (i j : Fin (6*m)) (ij : i≠j) :
    ∃ x y, TwinTransfer.on (flowerBase hm) i x ∧ TwinTransfer.on (flowerBase hm) j y ∧
      longPath (TwinTransfer.omitTwo (flowerBase hm) i j) (4*m-1) x y := by
  obtain ⟨x,xm,y,ym,p,pn,c,h,t,ll⟩ := flower_p_global hm odd ij
  exact ⟨x,y,(end_iff hm i x).mp xm,(end_iff hm j y).mp ym,⟨p,pn,
    chain_mono (to_omit_two hm i j) _ c,h,t,ll⟩⟩

private theorem flower_one_edge {m : Nat} (hm : 5≤m) (odd : m%2=1) (i : Fin (6*m)) (x : Fin (4*m)) :
    ∃ y, TwinTransfer.on (flowerBase hm) i y ∧
      longPath (TwinTransfer.omitOne (flowerBase hm) i) (4*m-globalQmiss x i) x y := by
  obtain ⟨a,am,y,ym,p,pn,c,h,t,ll⟩ := flower_q_global hm odd x i
  have eq : a=x := by simpa [globalEnds] using am
  subst a
  exact ⟨y,(end_iff hm i y).mp ym,⟨p,pn,chain_mono (to_omit_one hm i x) _ c,h,t,ll⟩⟩

theorem flower_old_edge_near {m : Nat} (hm : 5≤m) (odd : m%2=1) (i : Fin (6*m)) (x : Fin (4*m))
    (near : TwinTransfer.on (flowerBase hm) i x) :
    ∃ y, TwinTransfer.on (flowerBase hm) i y ∧ longPath (TwinTransfer.omitOne (flowerBase hm) i) (4*m-1) x y := by
  have e : globalQmiss x i=1 := if_pos ((end_iff hm i x).mpr near)
  simpa only [e] using flower_one_edge hm odd i x

theorem flower_old_edge_far {m : Nat} (hm : 5≤m) (odd : m%2=1) (i : Fin (6*m)) (x : Fin (4*m))
    (far : ¬TwinTransfer.on (flowerBase hm) i x) :
    ∃ y, TwinTransfer.on (flowerBase hm) i y ∧ longPath (TwinTransfer.omitOne (flowerBase hm) i) (4*m) x y := by
  have e : globalQmiss x i=0 := if_neg (fun p => far ((end_iff hm i x).mp p))
  simpa only [e,Nat.sub_zero] using flower_one_edge hm odd i x

#print axioms flower_two_edges
#print axioms flower_old_edge_near
#print axioms flower_old_edge_far
end LongCyclePartite.FlowerBase
