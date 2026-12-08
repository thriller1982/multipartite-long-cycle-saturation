import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_2_2_row0 : QRow := ⟨0,3,[7,3,18,16,17,1,0,2,19,15,11,8,10,14,12,13,9,5,4,6]⟩
private theorem q0_2_2_check0 : testQ 0 2 2 q0_2_2_row0 = true := by decide
def q0_2_2_row1 : QRow := ⟨0,5,[7,3,26,24,27,2,0,1,25,21,17,16,19,23,20,22,18,14,10,8,11,15,12,13,9,5,4,6]⟩
private theorem q0_2_2_check1 : testQ 0 2 2 q0_2_2_row1 = true := by decide
def q0_2_2_row2 : QRow := ⟨0,7,[7,3,34,32,35,2,0,1,33,29,25,24,27,31,28,30,26,22,18,16,17,21,20,23,19,15,11,8,10,14,12,13,9,5,4,6]⟩
private theorem q0_2_2_check2 : testQ 0 2 2 q0_2_2_row2 = true := by decide
def q0_2_2 : List QRow := [q0_2_2_row0,q0_2_2_row1,q0_2_2_row2]
theorem q0_2_2_valid : q0_2_2.all (testQ 0 2 2) = true := by
  simp only [q0_2_2,List.all_cons,List.all_nil,Bool.true_and,q0_2_2_check0,q0_2_2_check1,q0_2_2_check2]
theorem q0_2_2_coverage : q0_2_2.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
