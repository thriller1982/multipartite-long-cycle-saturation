import OddSubdivisionCycle

namespace LongCyclePartite.TwinTransfer.OddSubdivision

variable {r s : Nat} (D : Base r s)

private def toPoint : Vertex r s → Point r s
  | .inl x => .old x
  | .inr i => .mid i

private def fromPoint : Point r s → Vertex r s
  | .old x => .inl x
  | .mid i => .inr i
  | _ => .inl ⟨0, by have := D.fewOld; omega⟩

private theorem restrict_adj {a b : Vertex r s}
    (e : TwinTransfer.adj D (toPoint a) (toPoint b)) : adj D a b := by
  cases a <;> cases b <;> exact e

private theorem pure_chain {q : List (Point r s)} (h : chain (TwinTransfer.adj D) q)
    (key : ∀ x∈q, toPoint (fromPoint D x) = x) :
    chain (adj D) (q.map (fromPoint D)) := by
  induction q with
  | nil => trivial
  | cons x t ih =>
    cases t with
    | nil => trivial
    | cons y t =>
      refine ⟨restrict_adj D ?_, ih h.2 (fun z zm => key _ (List.mem_cons_of_mem _ zm))⟩
      rw [key x (by simp), key y (by simp)]
      exact h.1

private structure PurePath (D : Base r s) (ok : Fin s → Prop) (d : Nat) (x y : Fin r) where
  route : List (Vertex r s)
  nd : route.Nodup
  chain : LongCyclePartite.chain (adj D) route
  start : route.head? = some (.inl x)
  finish : route.getLast? = some (.inl y)
  len : 2*d-1 ≤ route.length
  avoid : ∀ i, ¬ ok i → Sum.inr i ∉ route

private theorem pure_inflate {ok : Fin s → Prop} {d : Nat} {x y : Fin r}
    (p : longPath (oldWhen D ok) d x y) : Nonempty (PurePath D ok d x y) := by
  obtain ⟨q,nd,ch,h,t,l⟩ := p
  obtain ⟨P⟩ := inflate D false q nd ch h t
  have key : ∀ z ∈ P.route, toPoint (fromPoint D z) = z := by
    intro z zm
    rcases P.types _ zm with ⟨w,rfl⟩|⟨i,rfl⟩
    · rfl
    · simp [midLabel, toPoint, fromPoint]
  refine ⟨⟨P.route.map (fromPoint D), ?_, pure_chain D P.follows key, ?_, ?_, ?_, ?_⟩⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ P.nodup
    intro a b am bm ne eq
    exact ne ((key a am).symm.trans ((congrArg toPoint eq).trans (key b bm)))
  · simp [List.head?_map, P.first, fromPoint]
  · simp [List.getLast?_map, P.last, fromPoint]
  · simp [P.size]; omega
  · intro i ni m
    obtain ⟨z,zm,eq⟩ := List.mem_map.mp m
    have hz : z = Point.mid i := (key z zm).symm.trans (congrArg toPoint eq)
    exact inflated_avoid_mid D P ni (hz ▸ zm)

private theorem extend_right {ok : Fin s → Prop} {d : Nat} {x y : Fin r}
    (P : PurePath D ok d x y) {i : Fin s} (ym : on D i y) (ni : ¬ ok i) :
    let q := P.route ++ [Sum.inr i]
    q.Nodup ∧ chain (adj D) q ∧ q.head? = some (.inl x) ∧
      q.getLast? = some (.inr i) ∧ 2*d ≤ q.length := by
  have nd := Alternating.nodup_add_last P.route (Sum.inr i) (P.avoid i ni) P.nd
  have ch := chain_append_one P.chain P.finish (show adj D (.inl y) (.inr i) from ym)
  have h : (P.route ++ [Sum.inr i]).head? = some (.inl x) := by
    cases e : P.route with
    | nil => have impossible := P.start; simp [e] at impossible
    | cons a t => simpa [e] using P.start
  have t : (P.route ++ [Sum.inr i]).getLast? = some (.inr i) := by
    rw [List.getLast?_append]; rfl
  exact ⟨nd,ch,h,t,by
    have len := P.len
    simp only [List.length_append,List.length_singleton]
    omega⟩

theorem old_mid {d : Nat} {x y : Fin r} {i : Fin s}
    (ym : on D i y) (p : longPath (omitOne D i) d x y) :
    longPath (adj D) (2*d) (.inl x) (.inr i) := by
  obtain ⟨P⟩ := pure_inflate D p
  obtain ⟨nd,ch,h,t,len⟩ := extend_right D P ym (fun h => h rfl)
  exact ⟨_,nd,ch,h,t,len⟩

theorem mid_mid {d : Nat} {x y : Fin r} {i j : Fin s}
    (ij : i ≠ j) (xm : on D i x) (ym : on D j y) (p : longPath (omitTwo D i j) d x y) :
    longPath (adj D) (2*d+1) (.inr i) (.inr j) := by
  obtain ⟨P⟩ := pure_inflate D p
  obtain ⟨nd,ch,h,t,len⟩ := extend_right D P ym (fun f => f.2 rfl)
  have fresh : Sum.inr i ∉ P.route ++ [Sum.inr j] := by
    simp [P.avoid i (fun f => f.1 rfl), ij]
  refine ⟨.inr i :: (P.route ++ [.inr j]), List.nodup_cons.mpr ⟨fresh,nd⟩,
    chain_prepend ch h (show adj D (.inr i) (.inl x) from xm),rfl,?_,?_⟩
  · rw [List.getLast?_cons, t]; rfl
  · simp at len ⊢; omega

#print axioms old_mid
#print axioms mid_mid
end LongCyclePartite.TwinTransfer.OddSubdivision
