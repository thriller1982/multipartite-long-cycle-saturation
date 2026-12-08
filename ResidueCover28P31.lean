import ResidueWords28P201
import ResidueWords28P202
import ResidueWords28P203

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP31 (j : Fin 42) (low : 31<j.val) : pGoal base e31 j := by
  have cases : j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 31 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p31_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p31_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p31_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p31_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p31_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p31_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p31_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p31_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p31_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p31_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
