import ResidueWords28P127
import ResidueWords28P128
import ResidueWords28P129
import ResidueWords28P130
import ResidueWords28P131
import ResidueWords28P132
import ResidueWords28P133

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP15 (j : Fin 42) (low : 15<j.val) : pGoal base e15 j := by
  have cases : j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 15 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p15_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p15_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p15_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p15_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p15_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p15_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p15_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p15_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p15_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p15_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p15_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p15_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p15_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p15_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p15_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p15_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p15_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p15_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p15_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p15_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p15_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p15_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p15_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p15_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p15_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p15_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
