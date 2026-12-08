import ResidueWords28P120
import ResidueWords28P121
import ResidueWords28P122
import ResidueWords28P123
import ResidueWords28P124
import ResidueWords28P125
import ResidueWords28P126
import ResidueWords28P127

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP14 (j : Fin 42) (low : 14<j.val) : pGoal base e14 j := by
  have cases : j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 14 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p14_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p14_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p14_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p14_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p14_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p14_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p14_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p14_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p14_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p14_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p14_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p14_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p14_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p14_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p14_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p14_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p14_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p14_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p14_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p14_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p14_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p14_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p14_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p14_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p14_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p14_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p14_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
