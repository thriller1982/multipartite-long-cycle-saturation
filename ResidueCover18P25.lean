import ResidueWords18P087

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem coverP25 (j : Fin 27) (low : 25<j.val) : pGoal base e25 j := by
  have cases : j.val = 26 := by
    have hi := j.isLt
    have lo : 25 < j.val := low
    omega
  have eq : j = e26 := Fin.ext cases
  rw [eq]
  exact p25_26

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
