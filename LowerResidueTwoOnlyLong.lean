import LowerResidueTwoCubicEnd

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton

theorem residue_two_only_single_long {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es) {s : Nat}
    (sat : saturated G (4*s+2)) (hs : 4≤s) (hk : 3≤k) (hn : 0<n)
    (bm : MaximalRobust G.adj A) (has : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (low : ∃ y,y∈lowList G A vs) (budget : es.length=vs.length+s+1) :
    (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length ∧
    (doubleEdges G A es).length=1 ∧ (highListOf G A vs).length=2*s+1 ∧
    ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=1 := by
  obtain ⟨rank, cases'⟩ := Q.residue_two_final_two_cases sat hs hk hn bm has vn all ex big five low budget
  refine ⟨rank,?_⟩
  rcases cases' with ⟨empty,hN,cube,nomix,x,xm,y,ym,xy,miss⟩|right
  · have tight : 2*(highListOf G A vs).length=4*s+2+2 := by omega
    exact False.elim (Q.residue_zero_cubic_split_impossible sat (by omega) hk hn bm has vn all ex empty
      tight ⟨2*s+1,by omega⟩ rank big cube @nomix xm ym xy miss)
  · exact right

#print axioms residue_two_only_single_long
end Skeleton
end LowerPath
end LongCyclePartite

