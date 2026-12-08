import ResidueWords28P189
import ResidueWords28P190
import ResidueWords28P191
import ResidueWords28P192

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP27 (j : Fin 42) (low : 27<j.val) : pGoal base e27 j := by
  have cases : j.val = 28 ∨ j.val = 29 ∨ j.val = 30 ∨ j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 27 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e28 := Fin.ext h
    rw [eq]
    exact p27_28
  · have eq : j = e29 := Fin.ext h
    rw [eq]
    exact p27_29
  · have eq : j = e30 := Fin.ext h
    rw [eq]
    exact p27_30
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p27_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p27_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p27_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p27_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p27_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p27_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p27_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p27_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p27_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p27_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p27_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
