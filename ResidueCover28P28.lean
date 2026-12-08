import ResidueWords28P192
import ResidueWords28P193
import ResidueWords28P194
import ResidueWords28P195

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP28 (j : Fin 42) (low : 28<j.val) : pGoal base e28 j := by
  have cases : j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 28 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p28_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p28_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p28_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p28_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p28_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p28_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p28_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p28_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p28_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p28_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p28_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p28_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p28_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
