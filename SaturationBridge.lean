import Model

namespace LongCyclePartite
variable {V : Type}

def longPath (adj : V → V → Prop) (ell : Nat) (x y : V) : Prop :=
  ∃ p : List V, p.Nodup ∧ chain adj p ∧ p.head? = some x ∧
    p.getLast? = some y ∧ ell ≤ p.length

theorem chain_mono {adj adj' : V → V → Prop} (h : ∀ {x y}, adj x y → adj' x y) :
    ∀ p : List V, chain adj p → chain adj' p
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: p, hp => ⟨h hp.1, chain_mono h (y :: p) hp.2⟩

theorem addEdge_closes {adj : V → V → Prop} {ell : Nat} {x y : V}
    (hmin : 3 ≤ ell) (hw : longPath adj ell x y) :
    longCycle (addEdge adj x y) ell := by
  obtain ⟨p, nd, ch, hx, hy, hl⟩ := hw
  refine ⟨p, x, y, nd, chain_mono (fun h => Or.inl h) p ch, hx, hy, ?_, hl, ?_⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Nat.le_trans hmin hl

theorem saturated_of_path_witnesses {k n ell : Nat} (G : HostSubgraph k n)
    (hmin : 3 ≤ ell) (free : ¬ longCycle G.adj ell)
    (paths : ∀ x y, x.1 ≠ y.1 → ¬G.adj x y → longPath G.adj ell x y) :
    saturated G ell :=
  ⟨free, fun x y hp hn => addEdge_closes hmin (paths x y hp hn)⟩

theorem oddEdges_less_than_conjectured (q total actual guess : Nat)
    (ha : actual + (2 * (q + 3) + 1) = total + (q + 3) * (q + 4))
    (hg : guess + 2 * (q + 3) = total + (q + 2) * (q + 2) + 4 * (q + 2)) :
    actual + (q + 1) = guess ∧ actual < guess := by
  have E := oddPolynomial q
  omega

#print axioms addEdge_closes
#print axioms saturated_of_path_witnesses
#print axioms oddEdges_less_than_conjectured
end LongCyclePartite
