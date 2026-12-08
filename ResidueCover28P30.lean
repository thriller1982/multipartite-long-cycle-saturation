import ResidueWords28P198
import ResidueWords28P199
import ResidueWords28P200
import ResidueWords28P201

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP30 (j : Fin 42) (low : 30<j.val) : pGoal base e30 j := by
  have cases : j.val = 31 ∨ j.val = 32 ∨ j.val = 33 ∨ j.val = 34 ∨ j.val = 35 ∨ j.val = 36 ∨ j.val = 37 ∨ j.val = 38 ∨ j.val = 39 ∨ j.val = 40 ∨ j.val = 41 := by
    have hi := j.isLt
    have lo : 30 < j.val := low
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h
  · have eq : j = e31 := Fin.ext h
    rw [eq]
    exact p30_31
  · have eq : j = e32 := Fin.ext h
    rw [eq]
    exact p30_32
  · have eq : j = e33 := Fin.ext h
    rw [eq]
    exact p30_33
  · have eq : j = e34 := Fin.ext h
    rw [eq]
    exact p30_34
  · have eq : j = e35 := Fin.ext h
    rw [eq]
    exact p30_35
  · have eq : j = e36 := Fin.ext h
    rw [eq]
    exact p30_36
  · have eq : j = e37 := Fin.ext h
    rw [eq]
    exact p30_37
  · have eq : j = e38 := Fin.ext h
    rw [eq]
    exact p30_38
  · have eq : j = e39 := Fin.ext h
    rw [eq]
    exact p30_39
  · have eq : j = e40 := Fin.ext h
    rw [eq]
    exact p30_40
  · have eq : j = e41 := Fin.ext h
    rw [eq]
    exact p30_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
