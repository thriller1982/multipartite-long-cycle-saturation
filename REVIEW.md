# Model alignment and review

## Definition check

1. **Spanning balanced host.** `Model.lean` uses all pairs `Fin k × Fin n`. An input graph is a relation on that finite vertex type; the partite field makes same-part adjacency impossible (including loops), and symmetry gives an undirected graph. There is no constraint on the degrees, colouring of a core, connectivity, or edge count in the model.
2. **Forbidden family.** A `longCycle adj ell` witness has a nodup ordered list, all successive adjacencies, the closing adjacency, and list length at least both `ell` and 3. Hence it is precisely a simple cycle in the required family. Reversing or rotating its presentation does not change existence.
3. **Saturation.** `saturated G ell` rules out that family in `G` and quantifies over every distinct-part missing pair. The augmented relation adds the edge in both orientations. A new forbidden cycle uses the inserted edge; deleting it gives an existing simple endpoint path on at least `ell` vertices. This is equivalence, not an extra requirement on the original problem.
4. **Counting and quantification.** `LowerPath.edgeCount` counts the list of allowed adjacent pairs in a canonical orientation; `canonicalEdges_exact` and `exact_edgeCount_unique` connect this to the witness lists. Each exact statement has both an existential saturated graph of the stated edge count and a universal lower bound on arbitrary saturated graphs.

The checked names below are qualified by the namespace `LongCyclePartite`. `Audit.lean` displays the actual signatures and reports their declarations' dependencies.

| Claim | Lean declaration |
|---|---|
| General lower bound | `LowerPath.quarter_lower_edgeCount` |
| Strict even lower bound | `LowerPath.strict_even_quarter_edgeCount` |
| Odd flower family | `TwinTransfer.OddSubdivision.flower_odd_exact` |
| Even flower family and v2 comparison | `FlowerBase.flower_even_exact` and `FlowerBase.flower_even_v2_gap` |
| 19 and 20 | `Odd19.petersen_odd19_exact` and `LowerPath.petersen_twin20_exact` |
| 33 and 53 | `TwinTransfer.OddSubdivision.exact_33` and `TwinTransfer.OddSubdivision.exact_53` |
| 34 and 54 | `TwinTransfer.ResidueGap.exact_34` and `TwinTransfer.ResidueGap.exact_54` |

## Proof and reproduction boundary

- For the lower bound, the actual graph yields a large cyclic block, a degree-two suppression multigraph and a simple skeleton. No skeleton property is a hypothesis of the public theorem. The two strict even residues are handled separately, and `LowerResidueTwoMain` combines both.
- The odd construction uses the ordinary subdivision, the even construction its one-twin version. The flower paths are built from literal short representatives, normalization, and a verified four-column insertion, not by extrapolating from finite orders.
- The fixed certificate checks explicitly test endpoints, true edge incidence, omission, length and distinctness. For the independent test, corrupting a path by duplicating its first vertex makes the checker reject; deleting an even twin also yields genuine missing pairs with no required path in the small test host.
- Lean 4.14.0, `--trust=0`, `Init` and project modules only. Axiom reports are permitted to name only the Lean standard `propext`, `Quot.sound` and `Classical.choice`. The verifier rejects proof placeholders, custom axioms, unsafe declarations and unchecked native decision methods. This is not a claim that the kernel implementation or the relation between mathematics in prose and its encoding is itself formally verified.
- The article-level comparison is specifically **public arXiv:2410.11194v2 §6, Conjecture 6.4**. The conjecture ranges over `ℓ > k ≥ 3`, `ℓ ≥ 6` and sufficiently large `n`. Use the intersection with the proved domain; for each such fixed threshold the construction works as `n` grows. The paper makes no claim about the contents of the journal version, a correction not inspected, or global firstness.
- No formula for all residues or for general larger part counts at even thresholds is claimed. In particular, the even lower bound at `ℓ=18` is not an exact value here.

## Attribution and licenses

Report theorem identifiers together with their parameter domains. The documents and original manuscript text are CC BY 4.0; the Lean code, executable checks and build tools are MIT. References and other third-party materials retain their own terms. AI assistance is disclosed in both manuscripts; the stated guarantees depend on the actual checked sources.
