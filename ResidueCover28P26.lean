import ResidueWords28P185
import ResidueWords28P186
import ResidueWords28P187
import ResidueWords28P188

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP26 (j : Fin 42) (low : 26<j.val) : pGoal base e26 j := by
  have cases : j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 26 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p26_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p26_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p26_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p26_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p26_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p26_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p26_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p26_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p26_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p26_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p26_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p26_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p26_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p26_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p26_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
