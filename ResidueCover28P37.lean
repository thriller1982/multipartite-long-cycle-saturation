import ResidueWords28P212
import ResidueWords28P213

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP37 (j : Fin 42) (low : 37<j.val) : pGoal base e37 j := by
  have cases : j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 37 < j.val := low
    omega
  rcases cases with h|h|h|h
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p37_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p37_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p37_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p37_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
