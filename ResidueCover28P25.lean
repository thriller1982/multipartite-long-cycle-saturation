import ResidueWords28P181
import ResidueWords28P182
import ResidueWords28P183
import ResidueWords28P184
import ResidueWords28P185

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP25 (j : Fin 42) (low : 25<j.val) : pGoal base e25 j := by
  have cases : j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 25 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p25_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p25_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p25_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p25_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p25_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p25_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p25_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p25_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p25_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p25_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p25_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p25_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p25_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p25_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p25_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p25_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
