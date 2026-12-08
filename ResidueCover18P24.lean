import ResidueWords18P087

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP24 (j : Fin 27) (low : 24<j.val) : pGoal base e24 j := by
  have cases : j.val = 25 ∨ j.val = 26 := by
    have hi := j.isLt
    have lo : 24 < j.val := low
    omega
  rcases cases with h|h
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p24_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p24_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
