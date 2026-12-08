import ResidueFixedChecks

namespace LongCyclePartite.TwinTransfer.ResidueGap
open LowerPath (EdgeEq)

def validTable {r s : Nat} (ends : Fin s→Fin r×Fin r) : Bool :=
  (Alternating.enum s).all fun i =>
    ((ends i).1 < (ends i).2) &&
    (Alternating.enum s).all fun j => i==j || ends i != ends j

theorem validTable_spec {r s : Nat} (ends : Fin s→Fin r×Fin r) (h : validTable ends=true) :
    (∀ i,(ends i).1<(ends i).2) ∧ (∀ {i j},ends i=ends j → i=j) := by
  constructor
  · intro i
    have z := List.all_eq_true.mp h i (Alternating.enum_mem i)
    exact of_decide_eq_true ((Bool.and_eq_true_iff.mp z).1)
  · intro i j eq
    have z := List.all_eq_true.mp h i (Alternating.enum_mem i)
    have q := List.all_eq_true.mp ((Bool.and_eq_true_iff.mp z).2) j (Alternating.enum_mem j)
    simpa [eq] using q

def baseOfTable {r s : Nat} (hr : 8≤r) (hs : 3≤s)
    (ends : Fin s→Fin r×Fin r) (ok : validTable ends=true) : Base r s where
  fewOld := hr
  fewEdges := hs
  endpoints := ends
  endsDiff i e := (Nat.lt_irrefl (ends i).2.val) (e ▸ (validTable_spec ends ok).1 i)
  noMulti := by
    intro i j h
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · exact (validTable_spec ends ok).2 (Prod.ext a b)
    · have u := (validTable_spec ends ok).1 i
      have v := (validTable_spec ends ok).1 j
      rw [a,b] at u
      exact False.elim (Nat.lt_asymm u v)

#print axioms baseOfTable
end LongCyclePartite.TwinTransfer.ResidueGap

