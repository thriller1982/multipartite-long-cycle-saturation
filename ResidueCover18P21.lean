import ResidueWords18P084
import ResidueWords18P085

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP21 (j : Fin 27) (low : 21<j.val) : pGoal base e21 j := by
  have cases : j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 21 < j.val := low
    omega
  rcases cases with h|h|h|h|h
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p21_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p21_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p21_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p21_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p21_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
