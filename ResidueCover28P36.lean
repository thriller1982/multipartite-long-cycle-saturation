import ResidueWords28P211
import ResidueWords28P212

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP36 (j : Fin 42) (low : 36<j.val) : pGoal base e36 j := by
  have cases : j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 36 < j.val := low
    omega
  rcases cases with h|h|h|h|h
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p36_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p36_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p36_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p36_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p36_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
