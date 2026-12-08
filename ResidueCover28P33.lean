import ResidueWords28P206
import ResidueWords28P207
import ResidueWords28P208

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP33 (j : Fin 42) (low : 33<j.val) : pGoal base e33 j := by
  have cases : j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 33 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p33_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p33_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p33_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p33_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p33_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p33_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p33_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p33_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
