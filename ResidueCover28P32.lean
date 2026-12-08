import ResidueWords28P204
import ResidueWords28P205
import ResidueWords28P206

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP32 (j : Fin 42) (low : 32<j.val) : pGoal base e32 j := by
  have cases : j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 32 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p32_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p32_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p32_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p32_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p32_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p32_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p32_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p32_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p32_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
