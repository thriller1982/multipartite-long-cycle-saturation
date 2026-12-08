import OddEdges

namespace LongCyclePartite
def claimed (ell k n : Nat) : Nat :=
  let r := (ell-2)/2
  k*n-(ell-1)+r*r+2*(ell-1-2*r)*r

namespace OddHost

theorem odd_family {h k n : Nat} (hh : 3 ≤ h) (hk : 3 ≤ k)
    (hl : k ≤ h+1) (hn : h ≤ n) :
    ∃ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n)),
      saturated G (2*h+1) ∧ ExactEdges G es ∧
      es.length + (2*h+1) = k*n + h*(h+1) ∧
      es.length + (h-2) = claimed (2*h+1) k n ∧
      es.length < claimed (2*h+1) k n := by
  let P : Params h k n := ⟨hk,hl,hn,by omega⟩
  have ct := counted P
  have hn2 : 2*h ≤ k*n := by
    calc
      2*h ≤ 2*n := Nat.mul_le_mul_left 2 hn
      _ ≤ k*n := Nat.mul_le_mul_right n (by omega)
  have he : h-3+3 = h := by omega
  have h2 : h-3+2 = h-1 := by omega
  have h4 : h-3+4 = h+1 := by omega
  have floor : (2*h+1-2)/2 = h-1 := by omega
  have rem : 2*h+1-1-2*(h-1) = 2 := by omega
  have guess : claimed (2*h+1) k n + 2*h = k*n+(h-1)*(h-1)+4*(h-1) := by
    unfold claimed
    simp only [floor,rem]
    omega
  have cmp := oddEdges_less_than_conjectured (h-3) (k*n) (edges P).length
    (claimed (2*h+1) k n) (by rwa [he,h4]) (by rwa [he,h2])
  refine ⟨graph P,edges P,odd_saturated P,edges_exact P,ct,?_,cmp.2⟩
  have equality : h-3+1 = h-2 := by omega
  simpa only [equality] using cmp.1

theorem core_hits_shorter_threshold {h k n : Nat} (P : Params h k n) (ht : 2 ≤ h) :
    longCycle (graph P).adj (2*h) := by
  let a : Fin h := ⟨0,P.hp⟩
  let b : Fin (h+1) := 0
  obtain ⟨p,nd,ch,hb,ha,len⟩ := Alternating.finite_right_left P.hp b a
  refine ⟨p.map (embed P), embed P (.inr b), embed P (.inl a),
    EdgeLists.map_nd (embed P) (embed_inj P) nd,
    chain_map (embed P) (core_edge P) p ch,?_,?_,core_edge P (by trivial),?_,?_⟩
  · simp [List.head?_map,hb]
  · simp [List.getLast?_map,ha]
  · simpa
  · simp
    omega

#print axioms odd_family
#print axioms core_hits_shorter_threshold
end OddHost
end LongCyclePartite

