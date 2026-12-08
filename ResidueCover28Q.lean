import ResidueCover28Q00
import ResidueCover28Q01
import ResidueCover28Q02
import ResidueCover28Q03
import ResidueCover28Q04
import ResidueCover28Q05
import ResidueCover28Q06
import ResidueCover28Q07
import ResidueCover28Q08
import ResidueCover28Q09
import ResidueCover28Q10
import ResidueCover28Q11
import ResidueCover28Q12
import ResidueCover28Q13
import ResidueCover28Q14
import ResidueCover28Q15
import ResidueCover28Q16
import ResidueCover28Q17
import ResidueCover28Q18
import ResidueCover28Q19
import ResidueCover28Q20
import ResidueCover28Q21
import ResidueCover28Q22
import ResidueCover28Q23
import ResidueCover28Q24
import ResidueCover28Q25
import ResidueCover28Q26
import ResidueCover28Q27

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

private theorem coverQBlock0 (i : Fin 28) (j : Fin 42)
    (_lo : 0 ≤ i.val) (hi : i.val < 4) : qGoal base i j := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases cases with h|h|h|h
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

private theorem coverQBlock1 (i : Fin 28) (j : Fin 42)
    (lo : 4 ≤ i.val) (hi : i.val < 8) : qGoal base i j := by
  have cases : i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases cases with h|h|h|h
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

private theorem coverQBlock2 (i : Fin 28) (j : Fin 42)
    (lo : 8 ≤ i.val) (hi : i.val < 12) : qGoal base i j := by
  have cases : i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  rcases cases with h|h|h|h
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

private theorem coverQBlock3 (i : Fin 28) (j : Fin 42)
    (lo : 12 ≤ i.val) (hi : i.val < 16) : qGoal base i j := by
  have cases : i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 := by omega
  rcases cases with h|h|h|h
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

private theorem coverQBlock4 (i : Fin 28) (j : Fin 42)
    (lo : 16 ≤ i.val) (hi : i.val < 20) : qGoal base i j := by
  have cases : i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 := by omega
  rcases cases with h|h|h|h
  · have eq : i = v16 := Fin.ext h
    rw [eq]
    exact coverQ16 j
  · have eq : i = v17 := Fin.ext h
    rw [eq]
    exact coverQ17 j
  · have eq : i = v18 := Fin.ext h
    rw [eq]
    exact coverQ18 j
  · have eq : i = v19 := Fin.ext h
    rw [eq]
    exact coverQ19 j

private theorem coverQBlock5 (i : Fin 28) (j : Fin 42)
    (lo : 20 ≤ i.val) (hi : i.val < 24) : qGoal base i j := by
  have cases : i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 := by omega
  rcases cases with h|h|h|h
  · have eq : i = v20 := Fin.ext h
    rw [eq]
    exact coverQ20 j
  · have eq : i = v21 := Fin.ext h
    rw [eq]
    exact coverQ21 j
  · have eq : i = v22 := Fin.ext h
    rw [eq]
    exact coverQ22 j
  · have eq : i = v23 := Fin.ext h
    rw [eq]
    exact coverQ23 j

private theorem coverQBlock6 (i : Fin 28) (j : Fin 42)
    (lo : 24 ≤ i.val) (_hi : i.val < 28) : qGoal base i j := by
  have cases : i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 := by omega
  rcases cases with h|h|h|h
  · have eq : i = v24 := Fin.ext h
    rw [eq]
    exact coverQ24 j
  · have eq : i = v25 := Fin.ext h
    rw [eq]
    exact coverQ25 j
  · have eq : i = v26 := Fin.ext h
    rw [eq]
    exact coverQ26 j
  · have eq : i = v27 := Fin.ext h
    rw [eq]
    exact coverQ27 j

theorem allQ (i : Fin 28) (j : Fin 42) : qGoal base i j := by
  have last : i.val < 28 := i.isLt
  by_cases h0 : i.val < 4
  · exact coverQBlock0 i j (by omega) h0
  by_cases h1 : i.val < 8
  · exact coverQBlock1 i j (by omega) h1
  by_cases h2 : i.val < 12
  · exact coverQBlock2 i j (by omega) h2
  by_cases h3 : i.val < 16
  · exact coverQBlock3 i j (by omega) h3
  by_cases h4 : i.val < 20
  · exact coverQBlock4 i j (by omega) h4
  by_cases h5 : i.val < 24
  · exact coverQBlock5 i j (by omega) h5
  exact coverQBlock6 i j (by omega) last

#print axioms allQ
end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
