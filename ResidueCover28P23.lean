import ResidueWords28P172
import ResidueWords28P173
import ResidueWords28P174
import ResidueWords28P175
import ResidueWords28P176

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP23 (j : Fin 42) (low : 23<j.val) : pGoal base e23 j := by
  have cases : j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 23 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p23_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p23_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p23_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p23_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p23_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p23_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p23_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p23_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p23_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p23_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p23_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p23_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p23_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p23_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p23_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p23_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p23_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p23_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
