import ResidueWords28P208
import ResidueWords28P209

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP34 (j : Fin 42) (low : 34<j.val) : pGoal base e34 j := by
  have cases : j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 34 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p34_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p34_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p34_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p34_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p34_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p34_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p34_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
