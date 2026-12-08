import LowerMain

namespace LongCyclePartite
namespace LowerPath

private theorem pair_key_idempotent {k n : Nat} (a b : Vertex k n) :
    pairKey (pairKey a b).1 (pairKey a b).2 = pairKey a b := by
  by_cases q : a.1.val<b.1.val ∨ (a.1.val=b.1.val ∧ a.2.val<b.2.val)
  · have eq : pairKey a b=(a,b) := if_pos q
    conv => lhs; rw [eq]
  · have eq : pairKey a b=(b,a) := if_neg q
    conv => lhs; rw [eq]
    exact key_swaps _ _

theorem exact_edgeCount_unique {k n : Nat} {G : HostSubgraph k n}
    {es : List (Vertex k n×Vertex k n)} (h : ExactEdges G es) :
    es.length=edgeCount G := by
  let f := fun t : Vertex k n×Vertex k n => pairKey t.1 t.2
  let L := es.map f
  have nd : L.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ h.1
    rintro ⟨a,b⟩ ⟨x,y⟩ am xm ne key
    rcases key_injective_unordered key with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ne rfl
    · exact h.2.1 _ _ am xm
  have same {z} : z∈L ↔ z∈canonicalEdges G := by
    constructor
    · intro m
      obtain ⟨⟨a,b⟩,ee,rfl⟩ := List.mem_map.mp m
      have ab := (h.2.2 a b).mpr (Or.inl ee)
      have good : G.adj (pairKey a b).1 (pairKey a b).2 := by
        rcases key_unordered a b with ⟨i,j⟩|⟨i,j⟩
        · exact i ▸ j ▸ ab
        · exact j ▸ i ▸ G.symmetric ab
      have eq := pair_key_idempotent a b
      change pairKey (pairKey a b).1 (pairKey a b).2 = ((pairKey a b).1,(pairKey a b).2) at eq
      exact canonical_mem.mpr ⟨eq,good⟩
    · rintro ee
      obtain ⟨a,b⟩ := z
      obtain ⟨ke,ab⟩ := canonical_mem.mp ee
      rcases (h.2.2 a b).mp ab with i|j
      · exact List.mem_map.mpr ⟨(a,b),i,ke⟩
      · exact List.mem_map.mpr ⟨(b,a),j,(key_swaps b a).trans ke⟩
  have e := Nat.le_antisymm (sub_length_left_nodup nd (fun {x} m => same.mp m))
    (sub_length_left_nodup (canonicalEdges_exact G).1 (fun {x} m => same.mpr m))
  simpa [L,edgeCount] using e

#print axioms exact_edgeCount_unique
end LowerPath
end LongCyclePartite