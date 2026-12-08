import ResidueWords28P213
import ResidueWords28P214

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP38 (j : Fin 42) (low : 38<j.val) : pGoal base e38 j := by
  have cases : j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 38 < j.val := low
    omega
  rcases cases with h|h|h
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p38_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p38_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p38_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
