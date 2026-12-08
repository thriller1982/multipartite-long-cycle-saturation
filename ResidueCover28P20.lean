import ResidueWords28P157
import ResidueWords28P158
import ResidueWords28P159
import ResidueWords28P160
import ResidueWords28P161
import ResidueWords28P162

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP20 (j : Fin 42) (low : 20<j.val) : pGoal base e20 j := by
  have cases : j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 20 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p20_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p20_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p20_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p20_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p20_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p20_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p20_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p20_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p20_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p20_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p20_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p20_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p20_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p20_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p20_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p20_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p20_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p20_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p20_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p20_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p20_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
