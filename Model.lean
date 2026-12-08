import Init

namespace LongCyclePartite
abbrev Vertex (k n : Nat) := Fin k × Fin n
structure HostSubgraph (k n : Nat) where
  adj : Vertex k n → Vertex k n → Prop
  symmetric : ∀ {x y}, adj x y → adj y x
  partite : ∀ {x y}, adj x y → x.1 ≠ y.1

def chain {V : Type} (adj : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => adj x y ∧ chain adj (y :: rest)

def longCycle {V : Type} (adj : V → V → Prop) (ell : Nat) : Prop :=
  ∃ (p : List V) (x y : V),
    p.Nodup ∧ chain adj p ∧ p.head? = some x ∧ p.getLast? = some y ∧
    adj y x ∧ ell ≤ p.length ∧ 3 ≤ p.length

def addEdge {V : Type} (adj : V → V → Prop) (x y : V) (u v : V) : Prop :=
  adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)

def saturated {k n : Nat} (G : HostSubgraph k n) (ell : Nat) : Prop :=
  ¬ longCycle G.adj ell ∧ ∀ x y, x.1 ≠ y.1 → ¬ G.adj x y →
    longCycle (addEdge G.adj x y) ell

theorem oddPolynomial (q : Nat) :
    (q + 2) * (q + 2) + 4 * (q + 2) + (2 * (q + 3) + 1) =
    (q + 3) * (q + 4) + (2 * (q + 3)) + (q + 1) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

#print axioms oddPolynomial
end LongCyclePartite

