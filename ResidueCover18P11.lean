import ResidueWords18P057
import ResidueWords18P058
import ResidueWords18P059
import ResidueWords18P060
import ResidueWords18P061

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP11 (j : Fin 27) (low : 11<j.val) : pGoal base e11 j := by
  have cases : j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 11 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e12 := Fin.ext h
    rw [eq]
    exact p11_12
  · have eq : j = e13 := Fin.ext h
    rw [eq]
    exact p11_13
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact p11_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p11_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p11_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p11_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p11_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p11_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p11_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p11_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p11_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p11_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p11_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p11_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p11_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
