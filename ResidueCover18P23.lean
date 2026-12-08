import ResidueWords18P086

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP23 (j : Fin 27) (low : 23<j.val) : pGoal base e23 j := by
  have cases : j.val = 24 ∨ j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 23 < j.val := low
    omega
  rcases cases with h|h|h
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p23_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p23_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p23_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
