import OddSubdivisionTransfer
import ResidueExact34
import ResidueExact54

namespace LongCyclePartite.TwinTransfer.OddSubdivision
open ResidueGap

theorem exact_33 {k n : Nat} (hk : 3≤k) (ub : k≤27) (hn : 18≤n) :
    (∃ G : HostSubgraph k n, saturated G 33 ∧ LowerPath.edgeCount G=k*n+9) ∧
    (∀ G : HostSubgraph k n, saturated G 33 → k*n+9≤LowerPath.edgeCount G) := by
  constructor
  · let D := Concrete18.base
    have p : GapPaths D :=
      fromGoals D Concrete18.base_forbids Concrete18.allP Concrete18.allQ
    obtain ⟨G,sa,ct⟩ := upper D (t:=17) (by decide) (Routes.ofGapPaths D p) hk ub hn (by omega)
    exact ⟨G,sa,by omega⟩
  · intro G sa
    have room := Nat.mul_le_mul hk hn
    exact LowerPath.quarter_lower_edgeCount G sa (by decide) hk (by omega)

theorem exact_53 {k n : Nat} (hk : 3≤k) (ub : k≤42) (hn : 28≤n) :
    (∃ G : HostSubgraph k n, saturated G 53 ∧ LowerPath.edgeCount G=k*n+14) ∧
    (∀ G : HostSubgraph k n, saturated G 53 → k*n+14≤LowerPath.edgeCount G) := by
  constructor
  · let D := Concrete28.base
    have p : GapPaths D :=
      fromGoals D Concrete28.base_forbids Concrete28.allP Concrete28.allQ
    obtain ⟨G,sa,ct⟩ := upper D (t:=27) (by decide) (Routes.ofGapPaths D p) hk ub hn (by omega)
    exact ⟨G,sa,by omega⟩
  · intro G sa
    have room := Nat.mul_le_mul hk hn
    exact LowerPath.quarter_lower_edgeCount G sa (by decide) hk (by omega)

#print axioms exact_33
#print axioms exact_53
end LongCyclePartite.TwinTransfer.OddSubdivision
