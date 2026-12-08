import ResidueWords28P210
import ResidueWords28P211

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP35 (j : Fin 42) (low : 35<j.val) : pGoal base e35 j := by
  have cases : j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 35 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p35_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p35_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p35_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p35_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p35_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p35_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
