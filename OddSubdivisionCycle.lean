import TwinRoster

namespace LongCyclePartite.TwinTransfer.OddSubdivision
open LowerPath (EdgeEq alternating_cycle_projection mem_first)

abbrev Vertex (r s : Nat) := Sum (Fin r) (Fin s)

variable {r s : Nat} (D : Base r s)

def adj : Vertex r s → Vertex r s → Prop
  | .inl x, .inr i => on D i x
  | .inr i, .inl x => on D i x
  | _, _ => False

theorem symm {x y : Vertex r s} (e : adj D x y) : adj D y x := by
  cases x <;> cases y <;> exact e

def flag : Vertex r s → Bool
  | .inl _ => true
  | .inr _ => false

theorem flip {x y : Vertex r s} (e : adj D x y) : flag x ≠ flag y := by
  cases x <;> cases y <;> simp_all [adj, flag]

private def via (x y : Vertex r s) : Prop :=
  ∃ z : Vertex r s, adj D x z ∧ adj D z y

private def proj : Vertex r s → Fin r
  | .inl x => x
  | .inr _ => ⟨0, by have := D.fewOld; omega⟩

private theorem old_eq {x : Vertex r s} (h : flag x = true) : x = .inl (proj D x) := by
  cases x <;> simp_all [flag, proj]

private theorem old_step {x y : Vertex r s} (e : via D x y) (hx : flag x = true)
    (hy : flag y = true) (hne : x ≠ y) : oldAdj D (proj D x) (proj D y) := by
  cases x with
  | inr i => simp [flag] at hx
  | inl a =>
    cases y with
    | inr j => simp [flag] at hy
    | inl b =>
      obtain ⟨z, ez, fz⟩ := e
      cases z with
      | inl z => exact False.elim ez
      | inr i =>
        change on D i a at ez
        change on D i b at fz
        have ab : a ≠ b := fun h => hne (congrArg Sum.inl h)
        refine ⟨i, trivial, ?_⟩
        rcases ez with e₁|e₂ <;> rcases fz with f₁|f₂
        · exact False.elim (ab (e₁.trans f₁.symm))
        · exact Or.inl ⟨e₁, f₂⟩
        · exact Or.inr ⟨e₂, f₁⟩
        · exact False.elim (ab (e₂.trans f₂.symm))

private theorem project_chain {p : List (Vertex r s)} (nd : p.Nodup)
    (ch : chain (via D) p) (flags : ∀ x ∈ p, flag x = true) :
    chain (oldAdj D) (p.map (proj D)) := by
  induction p with
  | nil => trivial
  | cons x t ih =>
    cases t with
    | nil => trivial
    | cons y t =>
      have ds := List.nodup_cons.mp nd
      exact ⟨old_step D ch.1 (flags x (by simp)) (flags y (by simp))
        (fun e => ds.1 (by simp [e])),
        ih ds.2 ch.2 (fun z zm => flags z (List.mem_cons_of_mem _ zm))⟩

private theorem end_ne {V : Type} {p : List V} {a b : V} (nd : p.Nodup)
    (h : p.head? = some a) (t : p.getLast? = some b) (sz : 2 ≤ p.length) : a ≠ b := by
  intro eq
  subst b
  cases p with
  | nil => cases h
  | cons z q =>
    have e : z = a := Option.some.inj h
    subst z
    cases q with
    | nil => simp at sz
    | cons z q =>
      have t' : (z::q).getLast? = some a := by simpa using t
      exact (List.nodup_cons.mp nd).1 (getLast_mem t')

theorem no_long {t : Nat} (ht : 4 ≤ t) (forbids : ¬ longCycle (oldAdj D) t) :
    ¬ longCycle (adj D) (2*t-1) := by
  intro c
  have step : ∀ {a b z}, adj D a b → adj D b z → flag a = true → via D a z :=
    fun e f _ => ⟨_, e, f⟩
  obtain ⟨p,a,b,nd,ch,hq,tq,ea,le,sz,flags⟩ :=
    alternating_cycle_projection flag (flip D) @step (by omega) c
  have pnd : (p.map (proj D)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y xm ym ne eq
    exact ne ((old_eq D (flags x xm)).trans
      ((congrArg Sum.inl eq).trans (old_eq D (flags y ym)).symm))
  have close := old_step D ea (flags b (getLast_mem tq)) (flags a (mem_first hq))
    (end_ne nd hq tq (by omega)).symm
  apply forbids
  exact ⟨p.map (proj D), proj D a, proj D b, pnd, project_chain D nd ch flags,
    by simp [List.head?_map,hq], by simp [List.getLast?_map,tq],
    close, by simp; omega, by simpa⟩

#print axioms no_long
end LongCyclePartite.TwinTransfer.OddSubdivision
