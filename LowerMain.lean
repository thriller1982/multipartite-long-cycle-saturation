import LowerNoBad

namespace LongCyclePartite
namespace LowerPath

open EdgeLists
open Alternating (enum enum_nodup enum_length)
open OddHost (verts mem_verts)

theorem quarter_lower_bound {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (el : 16≤ell)
    (hk : 3≤k) (room : ell≤k*n)
    (es : List (Vertex k n×Vertex k n)) (exactE : ExactEdges G es) :
    k*n+(ell+3)/4≤es.length := by
  have hn : 0<n := by
    by_cases h : n=0
    · simp [h] at room
      omega
    · omega
  let L : List (Vertex k n) := verts
  have nd : L.Nodup := prod_nd (enum_nodup _) (enum_nodup _)
  have size : L.length=k*n := by simp [L,verts]
  have wide : ell≤L.length := by rw [size]; exact room
  have total : ∀ x, x∈L := mem_verts
  apply quarter_lower_from_rank_charging G sat el hk hn nd total size wide exactE
  intro A am three big five _
  have small : 5≤(insideList L A).length := by omega
  let v : Vertex k n := (⟨0,by omega⟩,⟨0,hn⟩)
  obtain ⟨Q⟩ := actual_skeleton sat (by omega) am nd total small exactE v
  have no := exclude_actual_bad_ports sat (by omega) am nd total small five exactE Q
  exact lower_actual_rank_charging sat (by omega) (by omega) hn am three nd total small five exactE Q no

noncomputable def canonicalEdges {k n : Nat} (G : HostSubgraph k n) :
    List (Vertex k n×Vertex k n) := by
  classical
  exact (prod (verts (k:=k) (n:=n)) (verts (k:=k) (n:=n))).filter (fun e =>
    decide (pairKey e.1 e.2=e ∧ G.adj e.1 e.2))

theorem canonical_mem {k n : Nat} {G : HostSubgraph k n} {a b : Vertex k n} :
    (a,b)∈canonicalEdges G ↔ pairKey a b=(a,b) ∧ G.adj a b := by
  classical
  simp [canonicalEdges,prod_mem,mem_verts]

theorem canonicalEdges_exact {k n : Nat} (G : HostSubgraph k n) : ExactEdges G (canonicalEdges G) := by
  classical
  have z : ((verts (k:=k) (n:=n)) : List (Vertex k n)).Nodup :=
    prod_nd (enum_nodup _) (enum_nodup _)
  refine ⟨(prod_nd z z).filter _,?_,?_⟩
  · intro x y he rev
    have a := (canonical_mem.mp he)
    have b := (canonical_mem.mp rev)
    have bad : (x,y)=(y,x) := a.1.symm.trans ((key_swaps x y).trans b.1)
    exact G.partite a.2 (congrArg Prod.fst (congrArg Prod.fst bad))
  · intro x y
    constructor
    · intro adj
      by_cases h : pairKey x y=(x,y)
      · exact Or.inl (canonical_mem.mpr ⟨h,adj⟩)
      · have rev : pairKey x y=(y,x) := by
          unfold pairKey at *
          split
          · rename_i yes
            exact False.elim (h (if_pos yes))
          · rfl
        exact Or.inr (canonical_mem.mpr ⟨(key_swaps y x).trans rev,G.symmetric adj⟩)
    · intro mem
      exact mem.elim (fun h => (canonical_mem.mp h).2) (fun h => G.symmetric (canonical_mem.mp h).2)

noncomputable def edgeCount {k n : Nat} (G : HostSubgraph k n) : Nat := (canonicalEdges G).length

theorem quarter_lower_edgeCount {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (el : 16≤ell)
    (hk : 3≤k) (room : ell≤k*n) :
    k*n+(ell+3)/4≤edgeCount G :=
  quarter_lower_bound G sat el hk room _ (canonicalEdges_exact G)

#print axioms quarter_lower_bound
#print axioms canonicalEdges_exact
#print axioms quarter_lower_edgeCount
end LowerPath
end LongCyclePartite