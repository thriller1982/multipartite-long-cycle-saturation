import ResidueWords28P214

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP39 (j : Fin 42) (low : 39<j.val) : pGoal base e39 j := by
  have cases : j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 39 < j.val := low
    omega
  rcases cases with h|h
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p39_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p39_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
