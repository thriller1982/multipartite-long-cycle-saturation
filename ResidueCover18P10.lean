import ResidueWords18P053
import ResidueWords18P054
import ResidueWords18P055
import ResidueWords18P056
import ResidueWords18P057

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP10 (j : Fin 27) (low : 10<j.val) : pGoal base e10 j := by
  have cases : j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 10 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e11 := Fin.ext h
    rw [eq]
    exact p10_11
  · have eq : j = e12 := Fin.ext h
    rw [eq]
    exact p10_12
  · have eq : j = e13 := Fin.ext h
    rw [eq]
    exact p10_13
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact p10_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p10_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p10_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p10_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p10_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p10_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p10_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p10_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p10_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p10_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p10_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p10_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p10_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
