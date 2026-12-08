import ResidueWords18Q087
import ResidueWords18Q088
import ResidueWords18Q089
import ResidueWords18Q090
import ResidueWords18Q091
import ResidueWords18Q092
import ResidueWords18Q093
import ResidueWords18Q094

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverQ13 (j : Fin 27) : qGoal base v13 j := by
  have cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e0 := Fin.ext h
    rw [eq]
    exact q13_0
  · have eq : j = e1 := Fin.ext h
    rw [eq]
    exact q13_1
  · have eq : j = e2 := Fin.ext h
    rw [eq]
    exact q13_2
  · have eq : j = e3 := Fin.ext h
    rw [eq]
    exact q13_3
  · have eq : j = e4 := Fin.ext h
    rw [eq]
    exact q13_4
  · have eq : j = e5 := Fin.ext h
    rw [eq]
    exact q13_5
  · have eq : j = e6 := Fin.ext h
    rw [eq]
    exact q13_6
  · have eq : j = e7 := Fin.ext h
    rw [eq]
    exact q13_7
  · have eq : j = e8 := Fin.ext h
    rw [eq]
    exact q13_8
  · have eq : j = e9 := Fin.ext h
    rw [eq]
    exact q13_9
  · have eq : j = e10 := Fin.ext h
    rw [eq]
    exact q13_10
  · have eq : j = e11 := Fin.ext h
    rw [eq]
    exact q13_11
  · have eq : j = e12 := Fin.ext h
    rw [eq]
    exact q13_12
  · have eq : j = e13 := Fin.ext h
    rw [eq]
    exact q13_13
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact q13_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact q13_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact q13_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact q13_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact q13_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact q13_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact q13_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact q13_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact q13_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact q13_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact q13_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact q13_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact q13_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
