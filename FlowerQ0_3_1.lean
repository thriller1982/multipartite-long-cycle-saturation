import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_3_1_row0 : QRow := ⟨0,3,[7,4,5,1,17,16,18,3,0,2,19,15,11,8,9,13,12,14,10,6]⟩
private theorem q0_3_1_check0 : testQ 0 3 1 q0_3_1_row0 = true := by decide
def q0_3_1_row1 : QRow := ⟨0,5,[6,2,27,24,26,3,0,1,25,21,17,16,19,23,20,22,18,14,10,8,11,15,12,13,9,5,4,7]⟩
private theorem q0_3_1_check1 : testQ 0 3 1 q0_3_1_row1 = true := by decide
def q0_3_1_row2 : QRow := ⟨0,7,[6,2,35,32,34,3,0,1,33,29,25,24,27,31,28,30,26,22,18,16,17,21,20,23,19,15,11,8,10,14,12,13,9,5,4,7]⟩
private theorem q0_3_1_check2 : testQ 0 3 1 q0_3_1_row2 = true := by decide
def q0_3_1 : List QRow := [q0_3_1_row0,q0_3_1_row1,q0_3_1_row2]
theorem q0_3_1_valid : q0_3_1.all (testQ 0 3 1) = true := by
  simp only [q0_3_1,List.all_cons,List.all_nil,Bool.true_and,q0_3_1_check0,q0_3_1_check1,q0_3_1_check2]
theorem q0_3_1_coverage : q0_3_1.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
