import ResidueFixedBase

namespace LongCyclePartite.TwinTransfer.ResidueGap

def rowOK {r s : Nat} (ends : Fin s → Fin r × Fin r)
    (inverse : Fin r × Fin r → Nat) (i : Fin s) : Bool :=
  decide ((ends i).1 < (ends i).2) && inverse (ends i) == i.val

def span {s : Nat} (a b : Nat) : List (Fin s) :=
  (Alternating.enum s).filter (fun i => decide (a ≤ i.val ∧ i.val < b))

theorem span_mem {s a b : Nat} {i : Fin s} (lo : a ≤ i.val) (hi : i.val < b) :
    i ∈ span a b := by
  exact List.mem_filter.mpr ⟨Alternating.enum_mem i,by simp [lo,hi]⟩

theorem rowOK_of_span {r s a b : Nat} {ends : Fin s → Fin r × Fin r}
    {inverse : Fin r × Fin r → Nat}
    (h : (span (s:=s) a b).all (rowOK ends inverse) = true)
    {i : Fin s} (lo : a ≤ i.val) (hi : i.val < b) : rowOK ends inverse i = true :=
  List.all_eq_true.mp h i (span_mem lo hi)

def baseOfRows {r s : Nat} (hr : 8 ≤ r) (hs : 3 ≤ s) (ends : Fin s → Fin r × Fin r)
    (inverse : Fin r × Fin r → Nat) (ok : ∀ i,rowOK ends inverse i = true) : Base r s where
  fewOld := hr
  fewEdges := hs
  endpoints := ends
  endsDiff i := by
    have h : (ends i).1 < (ends i).2 := of_decide_eq_true ((Bool.and_eq_true_iff.mp (ok i)).1)
    intro e
    exact Nat.lt_irrefl (ends i).2.val (e ▸ h)
  noMulti := by
    intro i j h
    have si := of_decide_eq_true ((Bool.and_eq_true_iff.mp (ok i)).1)
    have sj := of_decide_eq_true ((Bool.and_eq_true_iff.mp (ok j)).1)
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · have q := congrArg inverse (Prod.ext a b)
      have li : inverse (ends i) = i.val := beq_iff_eq.mp ((Bool.and_eq_true_iff.mp (ok i)).2)
      have lj : inverse (ends j) = j.val := beq_iff_eq.mp ((Bool.and_eq_true_iff.mp (ok j)).2)
      exact Fin.ext (li.symm.trans (q.trans lj))
    · rw [a,b] at si
      exact False.elim (Nat.lt_asymm si sj)

#print axioms baseOfRows
end LongCyclePartite.TwinTransfer.ResidueGap


