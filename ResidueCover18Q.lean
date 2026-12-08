import ResidueCover18Q00
import ResidueCover18Q01
import ResidueCover18Q02
import ResidueCover18Q03
import ResidueCover18Q04
import ResidueCover18Q05
import ResidueCover18Q06
import ResidueCover18Q07
import ResidueCover18Q08
import ResidueCover18Q09
import ResidueCover18Q10
import ResidueCover18Q11
import ResidueCover18Q12
import ResidueCover18Q13
import ResidueCover18Q14
import ResidueCover18Q15
import ResidueCover18Q16
import ResidueCover18Q17

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem allQ (i : Fin 18) (j : Fin 27) : qGoal base i j := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 := by
    have hi := i.isLt
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : i = v0 := Fin.ext h
    rw [eq]
    exact coverQ0 j
  · have eq : i = v1 := Fin.ext h
    rw [eq]
    exact coverQ1 j
  · have eq : i = v2 := Fin.ext h
    rw [eq]
    exact coverQ2 j
  · have eq : i = v3 := Fin.ext h
    rw [eq]
    exact coverQ3 j
  · have eq : i = v4 := Fin.ext h
    rw [eq]
    exact coverQ4 j
  · have eq : i = v5 := Fin.ext h
    rw [eq]
    exact coverQ5 j
  · have eq : i = v6 := Fin.ext h
    rw [eq]
    exact coverQ6 j
  · have eq : i = v7 := Fin.ext h
    rw [eq]
    exact coverQ7 j
  · have eq : i = v8 := Fin.ext h
    rw [eq]
    exact coverQ8 j
  · have eq : i = v9 := Fin.ext h
    rw [eq]
    exact coverQ9 j
  · have eq : i = v10 := Fin.ext h
    rw [eq]
    exact coverQ10 j
  · have eq : i = v11 := Fin.ext h
    rw [eq]
    exact coverQ11 j
  · have eq : i = v12 := Fin.ext h
    rw [eq]
    exact coverQ12 j
  · have eq : i = v13 := Fin.ext h
    rw [eq]
    exact coverQ13 j
  · have eq : i = v14 := Fin.ext h
    rw [eq]
    exact coverQ14 j
  · have eq : i = v15 := Fin.ext h
    rw [eq]
    exact coverQ15 j
  · have eq : i = v16 := Fin.ext h
    rw [eq]
    exact coverQ16 j
  · have eq : i = v17 := Fin.ext h
    rw [eq]
    exact coverQ17 j

#print axioms allQ
end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
