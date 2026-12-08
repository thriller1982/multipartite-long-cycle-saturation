import LowerEvenSaturatedSlots

namespace LongCyclePartite
namespace LowerPath

theorem actual_even_candidate {k n ell s : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell)
    (ell4 : ell=4*s) (el : 16≤ell) (hk : 3≤k) (hn : 0<n)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (room : ell≤vs.length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (budget : es.length=vs.length+s) :
    ∃ (A : CoreV k n → Prop), MaximalRobust G.adj A ∧ HasThree A ∧
      ell≤(insideList vs A).length ∧ 5≤(highListOf G A vs).length ∧
      (∃ t, t∈lowList G A vs) ∧ Nonempty (Skeleton G A vs es) := by
  have tight : es.length+9 < vs.length+ell := by omega
  obtain ⟨A,bm,ht,large⟩ := large_cyclic_block_exists G sat (by omega) hk hn vn all exactE room tight
  have five : 5≤(highListOf G A vs).length := by
    apply Classical.byContradiction
    intro w
    have d := large_block_dense_strict G sat (by omega) hn el vn all exactE bm ht large
      (Or.inl (by omega))
    omega
  have lo : ∃ t, t∈lowList G A vs := by
    apply Classical.byContradiction
    intro no
    have dense : ∀ x, A x → ¬ LowAt (Induced G.adj A) x := fun x a l =>
      no ⟨x,mem_low_list.mpr ⟨all x,a,l⟩⟩
    have d := large_block_dense_strict G sat (by omega) hn el vn all exactE bm ht large (Or.inr dense)
    omega
  let v : CoreV k n := (⟨0,by omega⟩,⟨0,hn⟩)
  exact ⟨A,bm,ht,large,five,lo,actual_skeleton sat (by omega) bm vn all (by omega) exactE v⟩

#print axioms actual_even_candidate
end LowerPath
end LongCyclePartite