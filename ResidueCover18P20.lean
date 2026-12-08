import ResidueWords18P082
import ResidueWords18P083

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP20 (j : Fin 27) (low : 20<j.val) : pGoal base e20 j := by
  have cases : j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 20 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p20_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p20_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p20_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p20_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p20_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p20_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
