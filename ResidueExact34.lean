import ResidueCut18
import ResidueCover18P
import ResidueCover18Q
import FlowerEvenV2

namespace LongCyclePartite.TwinTransfer.ResidueGap

theorem exact_34 {n : Nat} (hn : 26≤n) :
    (∃ G : HostSubgraph 3 n, saturated G 34 ∧ LowerPath.edgeCount G=3*n+10) ∧
    (∀ G : HostSubgraph 3 n, saturated G 34 → 3*n+10≤LowerPath.edgeCount G) :=
  gap_exact_even_from_base (m:=9) Concrete18.base
    (fromGoals Concrete18.base Concrete18.base_forbids Concrete18.allP Concrete18.allQ)
    (by decide) (by omega) (by omega)

theorem exact_34_v2_count {n : Nat} (hn : 26≤n) :
    FlowerBase.v2Count 3 n 34=3*n+255 := by
  unfold FlowerBase.v2Count
  change 3*n-34+1+16*16+2*1*16=3*n+255
  omega

#print axioms exact_34
#print axioms exact_34_v2_count
end LongCyclePartite.TwinTransfer.ResidueGap

