import FlowerCyclePaint

namespace LongCyclePartite.FlowerBase

open LowerPath (EdgeEq)

theorem endpoints_model_adjacent {m : Nat} (hm : 5≤m) (i : Fin (6*m)) :
    modelAdj m (endpointMap i).1 (endpointMap i).2 := by
  let u := (endpointMap i).1
  let v := (endpointMap i).2
  have K := kind_lt i
  have C := col_lt i
  have uc : u.val/4=(leftCoord i).1 := congrArg Prod.fst (end_left_coords i)
  have vc : v.val/4=(rightCoord i).1 := congrArg Prod.fst (end_right_coords i)
  have ut : u.val%4=(leftCoord i).2 := congrArg Prod.snd (end_left_coords i)
  have vt : v.val%4=(rightCoord i).2 := congrArg Prod.snd (end_right_coords i)
  change FlowerCertificates.adjacent m u.val v.val=true
  rw [adjacent_coordinate_iff,uc,vc,ut,vt]
  by_cases sp : kind i<3
  · exact Or.inl (by simp [leftCoord,rightCoord,sp,spokeAt])
  · apply Or.inr
    have d : 0<kind i-2 := by omega
    by_cases seam : column i+1=m
    · simp [leftCoord,rightCoord,sp,seam,nextColumn]
      have cn : column i≠0 := by omega
      have sn : swing (kind i-2)≠0 := by unfold swing; split <;> omega
      exact ⟨cn,Nat.ne_of_gt d,sn,Or.inr (Or.inr (Or.inl ⟨seam,rfl,rfl⟩))⟩
    · simp [leftCoord,rightCoord,sp,seam,nextColumn,wiresAt]
      omega

theorem flower_old_model {m : Nat} (hm : 5≤m) {x y : Fin (4*m)} :
    TwinTransfer.oldAdj (flowerBase hm) x y ↔ modelAdj m x y := by
  constructor
  · rintro ⟨i,_,e⟩
    change EdgeEq x y (endpointMap i) at e
    rcases e with ⟨xx,yy⟩|⟨xx,yy⟩
    · rw [xx,yy]
      exact endpoints_model_adjacent hm i
    · rw [xx,yy]
      exact adjacent_model_symm (endpoints_model_adjacent hm i)
  · intro e
    obtain ⟨i,ix⟩ := adjacency_to_flower_edge hm e
    exact ⟨i,trivial,ix⟩

theorem flower_non_hamilton {m : Nat} (hm : 5≤m) (odd : m%2=1) :
    ¬longCycle (TwinTransfer.oldAdj (flowerBase hm)) (4*m) := by
  rintro ⟨p,a,b,pn,ch,hd,tl,cl,len,min⟩
  apply CycleCut.raw_flower_non_hamilton hm odd
  exact ⟨p,a,b,pn,chain_mono (fun e => (flower_old_model hm).mp e) _ ch,
    hd,tl,(flower_old_model hm).mp cl,len,min⟩

theorem flower_all_path_properties {m : Nat} (hm : 5≤m) (odd : m%2=1) :
    TwinTransfer.Paths (flowerBase hm) :=
  ⟨flower_non_hamilton hm odd,flower_two_edges hm odd,
    flower_old_edge_near hm odd,flower_old_edge_far hm odd⟩

theorem flower_even_exact {m n : Nat} (hm : 5≤m) (odd : m%2=1) (hn : 6*m-1≤n) :
    (∃ G : HostSubgraph 3 n, saturated G (8*m) ∧ LowerPath.edgeCount G=3*n+2*m+1) ∧
    (∀ G : HostSubgraph 3 n, saturated G (8*m) → 3*n+2*m+1≤LowerPath.edgeCount G) :=
  flower_exact_from_path_properties hm (flower_all_path_properties hm odd) hn

#print axioms flower_old_model
#print axioms flower_non_hamilton
#print axioms flower_all_path_properties
#print axioms flower_even_exact
end LongCyclePartite.FlowerBase
