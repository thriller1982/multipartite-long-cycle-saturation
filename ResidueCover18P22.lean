import ResidueWords18P085
import ResidueWords18P086

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP22 (j : Fin 27) (low : 22<j.val) : pGoal base e22 j := by
  have cases : j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 22 < j.val := low
    omega
  rcases cases with h|h|h|h
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p22_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p22_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p22_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p22_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
