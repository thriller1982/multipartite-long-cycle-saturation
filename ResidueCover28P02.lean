import ResidueWords28P020
import ResidueWords28P021
import ResidueWords28P022
import ResidueWords28P023
import ResidueWords28P024
import ResidueWords28P025
import ResidueWords28P026
import ResidueWords28P027
import ResidueWords28P028
import ResidueWords28P029

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP2 (j : Fin 42) (low : 2<j.val) : pGoal base e2 j := by
  have cases : j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 ∨ j.val = 25 ∨ j.val = 26 ∨ j.val = 27 ∨ j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 2 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e3 := Fin.ext h
    rw [eq]
    exact p2_3
  · have eq : j = e4 := Fin.ext h
    rw [eq]
    exact p2_4
  · have eq : j = e5 := Fin.ext h
    rw [eq]
    exact p2_5
  · have eq : j = e6 := Fin.ext h
    rw [eq]
    exact p2_6
  · have eq : j = e7 := Fin.ext h
    rw [eq]
    exact p2_7
  · have eq : j = e8 := Fin.ext h
    rw [eq]
    exact p2_8
  · have eq : j = e9 := Fin.ext h
    rw [eq]
    exact p2_9
  · have eq : j = e10 := Fin.ext h
    rw [eq]
    exact p2_10
  · have eq : j = e11 := Fin.ext h
    rw [eq]
    exact p2_11
  · have eq : j = e12 := Fin.ext h
    rw [eq]
    exact p2_12
  · have eq : j = e13 := Fin.ext h
    rw [eq]
    exact p2_13
  · have eq : j = e14 := Fin.ext h
    rw [eq]
    exact p2_14
  · have eq : j = e15 := Fin.ext h
    rw [eq]
    exact p2_15
  · have eq : j = e16 := Fin.ext h
    rw [eq]
    exact p2_16
  · have eq : j = e17 := Fin.ext h
    rw [eq]
    exact p2_17
  · have eq : j = e18 := Fin.ext h
    rw [eq]
    exact p2_18
  · have eq : j = e19 := Fin.ext h
    rw [eq]
    exact p2_19
  · have eq : j = e20 := Fin.ext h
    rw [eq]
    exact p2_20
  · have eq : j = e21 := Fin.ext h
    rw [eq]
    exact p2_21
  · have eq : j = e22 := Fin.ext h
    rw [eq]
    exact p2_22
  · have eq : j = e23 := Fin.ext h
    rw [eq]
    exact p2_23
  · have eq : j = e24 := Fin.ext h
    rw [eq]
    exact p2_24
  · have eq : j = e25 := Fin.ext h
    rw [eq]
    exact p2_25
  · have eq : j = e26 := Fin.ext h
    rw [eq]
    exact p2_26
  · have eq : j = e27 := Fin.ext h
    rw [eq]
    exact p2_27
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p2_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p2_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p2_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p2_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p2_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p2_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p2_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p2_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p2_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p2_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p2_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p2_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p2_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p2_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
