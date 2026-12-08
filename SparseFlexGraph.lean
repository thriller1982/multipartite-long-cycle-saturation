import MatchTheorem
namespace LongCyclePartite
namespace SparseFlex
open EdgeLists
open Alternating (enum enum_mem enum_nodup)

structure Data (L C k n : Nat) where
  size : 3 ≤ L
  nonempty : 0 < C
  embed : Fin C → Vertex k n
  inj : ∀ {u v}, embed u = embed v → u = v
  adj : Fin C → Fin C → Prop
  symm : ∀ {u v}, adj u v → adj v u
  partite : ∀ {u v}, adj u v → (embed u).1 ≠ (embed v).1
  forbids : ¬longCycle adj L
  missing : ∀ u v, (embed u).1 ≠ (embed v).1 → ¬adj u v → longPath adj L u v
  support : Fin k → Fin C
  leaf_path : ∀ (c : Fin k) (v : Fin C), (embed v).1 ≠ c →
    support c ≠ v → longPath adj (L-1) (support c) v
  supports_path : ∀ (c d : Fin k), c ≠ d → longPath adj (L-2) (support c) (support d)
  support_inj : ∀ {u v}, support u = support v → u = v
  support_elsewhere : ∀ u, (embed (support u)).1 ≠ u
  edges : List (Fin C × Fin C)
  edges_nodup : edges.Nodup
  edges_norev : ∀ u v, (u,v) ∈ edges → (v,u) ∉ edges
  edges_complete : ∀ u v, adj u v ↔ (u,v) ∈ edges ∨ (v,u) ∈ edges

variable {L C k n : Nat} (D : Data L C k n)

def leaf (x : Vertex k n) : Prop := ∀ v, D.embed v ≠ x
def root (x : Vertex k n) : Fin C := D.support x.1

def dir (x y : Vertex k n) : Prop :=
  (∃ (u v : Fin C), (u,v) ∈ D.edges ∧ x = D.embed u ∧ y = D.embed v)
  ∨ (leaf D x ∧ y = D.embed (root D x))

theorem crossed {x y : Vertex k n} (e : dir D x y) : x.1 ≠ y.1 := by
  rcases e with ⟨u,v,mem,rfl,rfl⟩ | ⟨_,rfl⟩
  · exact D.partite ((D.edges_complete u v).mpr (Or.inl mem))
  · exact (D.support_elsewhere x.1).symm

def graph : HostSubgraph k n where
  adj x y := dir D x y ∨ dir D y x
  symmetric := Or.symm
  partite e := e.elim (crossed D) (fun h => (crossed D h).symm)

theorem core_lift {x y : Fin C} (e : D.adj x y) :
    (graph D).adj (D.embed x) (D.embed y) := by
  rcases (D.edges_complete x y).mp e with e | e
  · exact Or.inl (Or.inl ⟨x,y,e,rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨y,x,e,rfl,rfl⟩)

theorem core_reflect {x y : Fin C}
    (e : (graph D).adj (D.embed x) (D.embed y)) : D.adj x y := by
  have oriented : ∀ {x y : Fin C}, dir D (D.embed x) (D.embed y) → D.adj x y := by
    intro x y g
    rcases g with ⟨u,v,mem,ea,eb⟩ | ⟨bad,_⟩
    · obtain rfl := D.inj ea
      obtain rfl := D.inj eb
      exact (D.edges_complete _ _).mpr (Or.inl mem)
    · exact False.elim (bad x rfl)
  exact e.elim oriented (fun g => D.symm (oriented g))

theorem attach_edge {x : Vertex k n} (lx : leaf D x) :
    (graph D).adj x (D.embed (root D x)) := Or.inl (Or.inr ⟨lx,rfl⟩)

theorem leaf_unique {x y : Vertex k n} (lx : leaf D x)
    (e : (graph D).adj x y) : y = D.embed (root D x) := by
  rcases e with (⟨u,v,m,ea,eb⟩ | ⟨_,ey⟩) | (⟨u,v,m,ea,eb⟩ | ⟨_,ex⟩)
  · exact False.elim (lx _ ea.symm)
  · exact ey
  · exact False.elim (lx _ eb.symm)
  · exact False.elim (lx _ ex.symm)

end SparseFlex
end LongCyclePartite