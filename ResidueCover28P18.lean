import ResidueWords28P146
import ResidueWords28P147
import ResidueWords28P148
import ResidueWords28P149
import ResidueWords28P150
import ResidueWords28P151

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP18 (j : Fin 42) (low : 18<j.val) : pGoal base e18 j := by
  have cases : j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 18 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p18_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p18_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p18_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p18_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p18_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p18_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p18_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p18_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p18_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p18_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p18_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p18_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p18_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p18_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p18_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p18_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p18_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p18_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p18_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p18_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p18_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p18_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p18_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
