import ResidueGapSupports
import TwinTransferMain
import LowerResidueTwoMain

namespace LongCyclePartite.TwinTransfer.ResidueGap
open SparseTyped

variable {r s : Nat} (D : Base r s)

def gapDatum {n : Nat} (P : GapPaths D) (hOld : r+2≤n) (hMid : s-1≤n) :
    Data (2*r-2) (r+s+3) 3 n (Point r s) where
  size := by have := D.fewOld; omega
  base := .twin
  vertices := vertices r s
  vertices_nodup := vertices_nd
  vertices_all := vertices_all
  vertices_len := vertices_len
  embed := embed D hOld hMid
  inj := embed_injective D
  adj := adj D
  symm := adj_sym D
  partite := color_partite D
  forbids := gap_core_no_long D P
  missing x y diff miss := all_missing D P diff miss
  support := supportPoint D
  leaf_path c v diff ne := path_weaken (by omega) (all_leaf_paths D P c diff ne)
  supports_path c d ne := path_weaken (by omega) (all_support_paths D P ne)
  support_inj := support_distinct D
  support_elsewhere := support_other_color D
  edges := edges D
  edges_nodup := edges_nd D
  edges_norev := edge_norev D
  edges_complete := edge_exact D

theorem gap_upper {n : Nat} (P : GapPaths D) (hOld : r+2≤n) (hMid : s-1≤n) :
    ∃ G : HostSubgraph 3 n, saturated G (2*r-2) ∧
      LowerPath.edgeCount G+(r+s+3)=3*n+(2*s+4) := by
  obtain ⟨G,es,sa,e,count⟩ := transfer (gapDatum D P hOld hMid)
  have size := edges_length D
  change es.length+(r+s+3)=3*n+(edges D).length at count
  rw [size,LowerPath.exact_edgeCount_unique e] at count
  exact ⟨G,sa,count⟩

theorem gap_exact_even_from_base {m n : Nat} (C : Base (2*m) (3*m)) (P : GapPaths C)
    (hm : 5≤m) (hOld : 2*m+2≤n) (hMid : 3*m-1≤n) :
    (∃ G : HostSubgraph 3 n, saturated G (4*m-2) ∧ LowerPath.edgeCount G=3*n+m+1) ∧
    (∀ G : HostSubgraph 3 n, saturated G (4*m-2) → 3*n+m+1≤LowerPath.edgeCount G) := by
  constructor
  · obtain ⟨G,h,e⟩ := gap_upper C P hOld hMid
    have e4 : 2*(2*m)-2=4*m-2 := by omega
    rw [e4] at h
    exact ⟨G,h,by omega⟩
  · intro G sa
    have h : 4*m-2=4*(m-1)+2 := by omega
    have p := LowerPath.residue_two_excess_edgeCount G (h ▸ sa) (by decide)
      (by omega : 4≤m-1) (by omega)
    omega

#print axioms gap_upper
#print axioms gap_exact_even_from_base
end LongCyclePartite.TwinTransfer.ResidueGap

