import ResidueWords28P134
import ResidueWords28P135
import ResidueWords28P136
import ResidueWords28P137
import ResidueWords28P138
import ResidueWords28P139
import ResidueWords28P140

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP16 (j : Fin 42) (low : 16<j.val) : pGoal base e16 j := by
  have cases : j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 16 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p16_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p16_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p16_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p16_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p16_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p16_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p16_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p16_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p16_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p16_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p16_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p16_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p16_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p16_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p16_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p16_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p16_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p16_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p16_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p16_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p16_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p16_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p16_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p16_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p16_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
