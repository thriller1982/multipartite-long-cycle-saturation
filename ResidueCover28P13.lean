import ResidueWords28P113
import ResidueWords28P114
import ResidueWords28P115
import ResidueWords28P116
import ResidueWords28P117
import ResidueWords28P118
import ResidueWords28P119
import ResidueWords28P120

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP13 (j : Fin 42) (low : 13<j.val) : pGoal base e13 j := by
  have cases : j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 13 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact p13_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p13_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p13_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p13_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p13_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p13_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p13_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p13_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p13_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p13_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p13_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p13_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p13_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p13_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p13_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p13_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p13_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p13_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p13_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p13_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p13_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p13_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p13_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p13_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p13_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p13_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p13_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p13_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
