import ResidueWords28P215

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem coverP40 (j : Fin 42) (low : 40<j.val) : pGoal base e40 j := by
  have cases : j.val = 41 := by
    have hi := j.isLt
    have lo : 40 < j.val := low
    omega
  have eq : j = e41 := Fin.ext cases
  rw [eq]
  exact p40_41

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
