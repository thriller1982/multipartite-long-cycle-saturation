import ResidueCut28
import ResidueCover28P
import ResidueCover28Q
import FlowerEvenV2

namespace LongCyclePartite.TwinTransfer.ResidueGap

theorem exact_54 {n : Nat} (hn : 41≤n) :
    (∃ G : HostSubgraph 3 n, saturated G 54 ∧ LowerPath.edgeCount G=3*n+15) ∧
    (∀ G : HostSubgraph 3 n, saturated G 54 → 3*n+15≤LowerPath.edgeCount G) :=
  gap_exact_even_from_base (m:=14) Concrete28.base
    (fromGoals Concrete28.base Concrete28.base_forbids Concrete28.allP Concrete28.allQ)
    (by decide) (by omega) (by omega)

theorem exact_54_v2_count {n : Nat} (hn : 41≤n) :
    FlowerBase.v2Count 3 n 54=3*n+675 := by
  unfold FlowerBase.v2Count
  change 3*n-54+1+26*26+2*1*26=3*n+675
  omega

#print axioms exact_54
#print axioms exact_54_v2_count
end LongCyclePartite.TwinTransfer.ResidueGap

