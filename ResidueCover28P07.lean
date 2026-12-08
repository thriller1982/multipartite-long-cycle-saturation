import ResidueWords28P066
import ResidueWords28P067
import ResidueWords28P068
import ResidueWords28P069
import ResidueWords28P070
import ResidueWords28P071
import ResidueWords28P072
import ResidueWords28P073
import ResidueWords28P074

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP7 (j : Fin 42) (low : 7<j.val) : pGoal base e7 j := by
  have cases : j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 7 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e8 := Fin.ext h
    rw [eq]
    exact p7_8
  · have eq : j = e9 := Fin.ext h
    rw [eq]
    exact p7_9
  · have eq : j = e10 := Fin.ext h
    rw [eq]
    exact p7_10
  · have eq : j = e11 := Fin.ext h
    rw [eq]
    exact p7_11
  · have eq : j = e12 := Fin.ext h
    rw [eq]
    exact p7_12
  · have eq : j = e13 := Fin.ext h
    rw [eq]
    exact p7_13
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact p7_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p7_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p7_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p7_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p7_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p7_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p7_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p7_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p7_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p7_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p7_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p7_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p7_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p7_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p7_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p7_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p7_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p7_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p7_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p7_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p7_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p7_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p7_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p7_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p7_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p7_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p7_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p7_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
