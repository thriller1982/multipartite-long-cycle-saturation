import ResidueWords28P106
import ResidueWords28P107
import ResidueWords28P108
import ResidueWords28P109
import ResidueWords28P110
import ResidueWords28P111
import ResidueWords28P112
import ResidueWords28P113

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP12 (j : Fin 42) (low : 12<j.val) : pGoal base e12 j := by
  have cases : j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 12 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e13 := Fin.ext h
    rw [eq]
    exact p12_13
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact p12_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p12_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p12_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p12_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p12_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p12_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p12_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p12_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p12_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p12_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p12_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p12_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p12_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p12_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p12_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p12_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p12_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p12_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p12_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p12_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p12_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p12_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p12_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p12_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p12_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p12_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p12_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p12_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
