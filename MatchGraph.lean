import MatchHost

namespace LongCyclePartite
namespace MatchHost
open MatchCore (Core Right R)
variable {a t i k n : Nat} {P : Params a t i k n} (S : Placement P)

def leaf (x : Vertex k n) : Prop := ∀ v, embed P v ≠ x
def root (x : Vertex k n) : Core a t i := .inr (S.root x.1)

def dir (x y : Vertex k n) : Prop :=
  (∃ (u : Fin a) (b : Right t i), x = embed P (.inl u) ∧ y = embed P (.inr b))
  ∨ (leaf (P:=P) x ∧ y = embed P (root S x))
  ∨ (∃ j : Fin t, x = embed P (.inr (bfalse j)) ∧ y = embed P (.inr (btrue j)))

theorem crossed {x y : Vertex k n} (e : dir S x y) : x.1 ≠ y.1 := by
  rcases e with ⟨u,b,rfl,rfl⟩ | ⟨_,rfl⟩ | ⟨j,rfl,rfl⟩
  · exact differentSides P _ _
  · exact (S.other x.1).symm
  · intro eq
    have e := congrArg Fin.val eq
    change 1 = 2 at e
    omega

def graph : HostSubgraph k n where
  adj x y := dir S x y ∨ dir S y x
  symmetric := Or.symm
  partite e := e.elim (crossed S) (fun h => (crossed S h).symm)

theorem core_edge {x y : Core a t i} (e : Alternating.adj x y) :
    (graph S).adj (embed P x) (embed P y) := by
  cases x <;> cases y
  · cases e
  · exact Or.inl (Or.inl ⟨_,_,rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨_,_,rfl,rfl⟩)
  · cases e

theorem special_edge (j : Fin t) :
    (graph S).adj (embed P (.inr (bfalse j))) (embed P (.inr (btrue j))) :=
  Or.inl (Or.inr (Or.inr ⟨j,rfl,rfl⟩))

theorem core_lift {x y : Core a t i} (e : R x y) :
    (graph S).adj (embed P x) (embed P y) := by
  rcases e with e | e
  · exact core_edge S e
  · cases h : MatchCore.mark x y with
    | none => simp [h] at e
    | some j =>
      obtain ⟨b,rfl,rfl⟩ := MatchCore.mark_shape h
      cases b
      · exact special_edge S j
      · exact (graph S).symmetric (special_edge S j)

theorem core_reflect {x y : Core a t i}
    (e : (graph S).adj (embed P x) (embed P y)) : R x y := by
  have oriented : ∀ {x y : Core a t i}, dir S (embed P x) (embed P y) → R x y := by
    intro x y g
    rcases g with ⟨u,b,ea,eb⟩ | ⟨bad,_⟩ | ⟨j,ea,eb⟩
    · obtain rfl := embed_inj P ea
      obtain rfl := embed_inj P eb
      exact Or.inl trivial
    · exact False.elim (bad x rfl)
    · obtain rfl := embed_inj P ea
      obtain rfl := embed_inj P eb
      apply Or.inr
      change (MatchCore.mark (MatchCore.side j false) (MatchCore.side j (!false))).isSome = true
      rw [MatchCore.mark_mates]
      rfl
  exact e.elim oriented (fun g => MatchCore.symm (oriented g))

theorem attach_edge {x : Vertex k n} (lx : leaf (P:=P) x) :
    (graph S).adj x (embed P (root S x)) := Or.inl (Or.inr (Or.inl ⟨lx,rfl⟩))

theorem leaf_unique {x y : Vertex k n} (lx : leaf (P:=P) x)
    (e : (graph S).adj x y) : y = embed P (root S x) := by
  rcases e with (⟨u,b,ea,eb⟩ | ⟨_,ey⟩ | ⟨j,ee,_⟩) | (⟨u,b,ea,eb⟩ | ⟨_,ex⟩ | ⟨j,_,ee⟩)
  · exact False.elim (lx _ ea.symm)
  · exact ey
  · exact False.elim (lx _ ee.symm)
  · exact False.elim (lx _ eb.symm)
  · exact False.elim (lx _ ex.symm)
  · exact False.elim (lx _ ee.symm)

theorem same_a_part (x y : Fin a) :
    (embed P (.inl x)).1 = (embed P (.inl y)).1 := rfl
end MatchHost
end LongCyclePartite