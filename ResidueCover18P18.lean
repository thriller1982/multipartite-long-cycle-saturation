import ResidueWords18P078
import ResidueWords18P079
import ResidueWords18P080

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP18 (j : Fin 27) (low : 18<j.val) : pGoal base e18 j := by
  have cases : j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 18 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p18_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p18_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p18_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p18_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p18_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p18_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p18_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p18_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
