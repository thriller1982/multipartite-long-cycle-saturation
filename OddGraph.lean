import OddHost
import PathKit

namespace LongCyclePartite
namespace OddHost

structure Params (h k n : Nat) where
  hk : 3 ≤ k
  hl : k ≤ h+1
  hn : h ≤ n
  hp : 0 < h

variable {h k n : Nat} (P : Params h k n)
abbrev C (h : Nat) := Sum (Fin h) (Fin (h+1))

def embed : C h → Vertex k n
  | .inl a => aVertex P.hk P.hn a
  | .inr b => bVertex P.hk P.hn P.hp b

theorem embed_inj {a b : C h} (e : embed P a = embed P b) : a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (a_inj P.hk P.hn e)
    | inr b => exact False.elim (ab_disjoint P.hk P.hn P.hp a b (congrArg Prod.fst e))
  | inr a =>
    cases b with
    | inl b => exact False.elim (ab_disjoint P.hk P.hn P.hp b a (congrArg Prod.fst e.symm))
    | inr b => exact congrArg Sum.inr (b_inj P.hk P.hn P.hp e)

def leaf (x : Vertex k n) : Prop := ∀ v, embed P v ≠ x
def root (x : Vertex k n) : C h := .inr (support P.hk P.hl x.1)

def dir (x y : Vertex k n) : Prop :=
  (∃ (a : Fin h) (b : Fin (h+1)), x = embed P (.inl a) ∧ y = embed P (.inr b))
  ∨ (leaf P x ∧ y = embed P (root P x))

def graph : HostSubgraph k n where
  adj x y := dir P x y ∨ dir P y x
  symmetric := Or.symm
  partite := by
    intro x y he
    have way : ∀ {x y}, dir P x y → x.1 ≠ y.1 := by
      intro u v e
      rcases e with ⟨a,b,rfl,rfl⟩ | ⟨_,rfl⟩
      · exact ab_disjoint P.hk P.hn P.hp a b
      · exact (support_other_part P.hk P.hl P.hn P.hp u.1).symm
    exact he.elim way (fun he => (way he).symm)

theorem core_edge {a b : C h} (e : Alternating.adj a b) :
    (graph P).adj (embed P a) (embed P b) := by
  cases a with
  | inl a =>
    cases b with
    | inl b => cases e
    | inr b => exact Or.inl (Or.inl ⟨a,b,rfl,rfl⟩)
  | inr a =>
    cases b with
    | inl b => exact Or.inr (Or.inl ⟨b,a,rfl,rfl⟩)
    | inr b => cases e

theorem core_reflect {a b : C h}
    (e : (graph P).adj (embed P a) (embed P b)) : Alternating.adj a b := by
  have way : ∀ {a b : C h}, dir P (embed P a) (embed P b) →
      ∃ (i : Fin h) (j : Fin (h+1)), a = .inl i ∧ b = .inr j := by
    intro a b e
    rcases e with ⟨i,j,h1,h2⟩ | ⟨bad,_⟩
    · exact ⟨i,j,embed_inj P h1,embed_inj P h2⟩
    · exact False.elim (bad a rfl)
  rcases e with e|e
  · obtain ⟨_,_,rfl,rfl⟩ := way e
    trivial
  · obtain ⟨_,_,rfl,rfl⟩ := way e
    trivial

theorem attach_edge {x : Vertex k n} (lx : leaf P x) :
    (graph P).adj x (embed P (root P x)) := Or.inl (Or.inr ⟨lx,rfl⟩)

theorem leaf_unique {x y : Vertex k n} (lx : leaf P x)
    (e : (graph P).adj x y) : y = embed P (root P x) := by
  rcases e with (⟨a,b,ea,eb⟩ | ⟨_,ey⟩) | (⟨a,b,ea,eb⟩ | ⟨_,ex⟩)
  · exact False.elim (lx (.inl a) ea.symm)
  · exact ey
  · exact False.elim (lx (.inr b) eb.symm)
  · exact False.elim (lx (root P y) ex.symm)

theorem same_a_part (a b : Fin h) :
    (embed P (.inl a)).1 = (embed P (.inl b)).1 := rfl

theorem roots_ne {x y : Vertex k n} (hne : x.1 ≠ y.1) : root P x ≠ root P y := by
  intro e
  exact hne (support_inj P.hk P.hl (Sum.inr.inj e))

end OddHost
end LongCyclePartite

