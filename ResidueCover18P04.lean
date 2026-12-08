import ResidueWords18P024
import ResidueWords18P025
import ResidueWords18P026
import ResidueWords18P027
import ResidueWords18P028
import ResidueWords18P029

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP4 (j : Fin 27) (low : 4<j.val) : pGoal base e4 j := by
  have cases : j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 4 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e5 := Fin.ext h
    rw [eq]
    exact p4_5
  · have eq : j = e6 := Fin.ext h
    rw [eq]
    exact p4_6
  · have eq : j = e7 := Fin.ext h
    rw [eq]
    exact p4_7
  · have eq : j = e8 := Fin.ext h
    rw [eq]
    exact p4_8
  · have eq : j = e9 := Fin.ext h
    rw [eq]
    exact p4_9
  · have eq : j = e10 := Fin.ext h
    rw [eq]
    exact p4_10
  · have eq : j = e11 := Fin.ext h
    rw [eq]
    exact p4_11
  · have eq : j = e12 := Fin.ext h
    rw [eq]
    exact p4_12
  · have eq : j = e13 := Fin.ext h
    rw [eq]
    exact p4_13
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact p4_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p4_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p4_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p4_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p4_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p4_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p4_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p4_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p4_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p4_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p4_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p4_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p4_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
