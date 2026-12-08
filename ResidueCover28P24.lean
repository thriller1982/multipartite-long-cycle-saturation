import ResidueWords28P177
import ResidueWords28P178
import ResidueWords28P179
import ResidueWords28P180
import ResidueWords28P181

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP24 (j : Fin 42) (low : 24<j.val) : pGoal base e24 j := by
  have cases : j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 24 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p24_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p24_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p24_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p24_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p24_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p24_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p24_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p24_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p24_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p24_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p24_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p24_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p24_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p24_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p24_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p24_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p24_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
