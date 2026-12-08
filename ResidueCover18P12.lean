import ResidueWords18P061
import ResidueWords18P062
import ResidueWords18P063
import ResidueWords18P064

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP12 (j : Fin 27) (low : 12<j.val) : pGoal base e12 j := by
  have cases : j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 12 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e13 := Fin.ext h
    rw [eq]
    exact p12_13
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact p12_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p12_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p12_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p12_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p12_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p12_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p12_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p12_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p12_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p12_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p12_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p12_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p12_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
