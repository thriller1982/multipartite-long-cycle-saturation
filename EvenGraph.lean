import EvenPaths

namespace LongCyclePartite
namespace EvenHost
open OddHost (aVertex bVertex a_inj b_inj ab_disjoint support support_other_part support_inj)
open OneChord (bzero bone zero_ne_one)

structure Params (h k n : Nat) where
  hk : 3 ≤ k
  hl : k ≤ h+2
  hn : h+1 ≤ n
  hp : 2 ≤ h

variable {h k n : Nat} (P : Params h k n)
abbrev C (h : Nat) := Sum (Fin h) (Fin (h+2))

def embed : C h → Vertex k n
  | .inl a => aVertex P.hk (by have := P.hn; omega) a
  | .inr b => bVertex P.hk P.hn (by have := P.hp; omega) b

theorem disjoint_parts (a : Fin h) (b : Fin (h+2)) :
    (embed P (.inl a)).1 ≠ (embed P (.inr b)).1 := by
  intro eq
  have e := congrArg Fin.val eq
  by_cases hb : b.val = 0 <;> simp [embed,aVertex,bVertex,hb] at e

theorem embed_inj {a b : C h} (e : embed P a = embed P b) : a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (a_inj P.hk (by have := P.hn; omega) e)
    | inr b => exact False.elim (disjoint_parts P a b (congrArg Prod.fst e))
  | inr a =>
    cases b with
    | inl b => exact False.elim (disjoint_parts P b a (congrArg Prod.fst e.symm))
    | inr b => exact congrArg Sum.inr (b_inj P.hk P.hn (by have := P.hp; omega) e)

def leaf (x : Vertex k n) : Prop := ∀ v, embed P v ≠ x
def root (x : Vertex k n) : C h := .inr (support P.hk P.hl x.1)

def dir (x y : Vertex k n) : Prop :=
  (∃ (a : Fin h) (b : Fin (h+2)), x = embed P (.inl a) ∧ y = embed P (.inr b))
  ∨ (leaf P x ∧ y = embed P (root P x))
  ∨ (x = embed P (.inr (bzero h)) ∧ y = embed P (.inr (bone h)))

def graph : HostSubgraph k n where
  adj x y := dir P x y ∨ dir P y x
  symmetric := Or.symm
  partite := by
    intro x y he
    have way : ∀ {x y}, dir P x y → x.1 ≠ y.1 := by
      intro u v e
      rcases e with ⟨a,b,rfl,rfl⟩ | ⟨_,rfl⟩ | ⟨rfl,rfl⟩
      · exact disjoint_parts P a b
      · exact (support_other_part P.hk P.hl P.hn (by have := P.hp; omega) u.1).symm
      · intro ee
        have ev := congrArg Fin.val ee
        simp [embed, bVertex, bzero, bone] at ev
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

theorem chord :
    (graph P).adj (embed P (.inr (bzero h))) (embed P (.inr (bone h))) :=
  Or.inl (Or.inr (Or.inr ⟨rfl,rfl⟩))

theorem core_lift {a b : C h} (e : OneChord.R h a b) :
    (graph P).adj (embed P a) (embed P b) := by
  rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact core_edge P e
  · exact chord P
  · exact (graph P).symmetric (chord P)

theorem core_reflect {a b : C h}
    (e : (graph P).adj (embed P a) (embed P b)) : OneChord.R h a b := by
  have way : ∀ {a b : C h}, dir P (embed P a) (embed P b) → OneChord.R h a b := by
    intro a b e
    rcases e with ⟨i,j,h1,h2⟩ | ⟨bad,_⟩ | ⟨h1,h2⟩
    · obtain rfl := embed_inj P h1
      obtain rfl := embed_inj P h2
      exact Or.inl trivial
    · exact False.elim (bad a rfl)
    · obtain rfl := embed_inj P h1
      obtain rfl := embed_inj P h2
      exact OneChord.rstep
  exact e.elim way (fun r => OneChord.symm (way r))

theorem b_same_part {a b : Fin (h+2)} (a0 : a ≠ bzero h) (b0 : b ≠ bzero h) :
    (embed P (.inr a)).1 = (embed P (.inr b)).1 := by
  have ha : a.val ≠ 0 := fun e => a0 (Fin.ext e)
  have hb : b.val ≠ 0 := fun e => b0 (Fin.ext e)
  simp [embed,bVertex,ha,hb]

theorem attach_edge {x : Vertex k n} (lx : leaf P x) :
    (graph P).adj x (embed P (root P x)) := Or.inl (Or.inr (Or.inl ⟨lx,rfl⟩))

theorem leaf_unique {x y : Vertex k n} (lx : leaf P x)
    (e : (graph P).adj x y) : y = embed P (root P x) := by
  rcases e with (⟨a,b,ea,eb⟩ | ⟨_,ey⟩ | ⟨ee,_⟩) | (⟨a,b,ea,eb⟩ | ⟨_,ex⟩ | ⟨_,ee⟩)
  · exact False.elim (lx (.inl a) ea.symm)
  · exact ey
  · exact False.elim (lx _ ee.symm)
  · exact False.elim (lx (.inr b) eb.symm)
  · exact False.elim (lx (root P y) ex.symm)
  · exact False.elim (lx _ ee.symm)

theorem same_a_part (a b : Fin h) :
    (embed P (.inl a)).1 = (embed P (.inl b)).1 := rfl

theorem roots_ne {x y : Vertex k n} (hne : x.1 ≠ y.1) : root P x ≠ root P y := by
  intro e
  exact hne (support_inj P.hk P.hl (Sum.inr.inj e))

end EvenHost
end LongCyclePartite