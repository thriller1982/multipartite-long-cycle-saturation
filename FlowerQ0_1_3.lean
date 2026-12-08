import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_1_3_row0 : QRow := ⟨0,3,[5,4,6,10,14,12,15,19,2,0,1,17,16,18,3,7,11,8,9]⟩
private theorem q0_1_3_check0 : testQ 0 1 3 q0_1_3_row0 = true := by decide
def q0_1_3_row1 : QRow := ⟨0,5,[5,4,6,10,14,12,13,17,21,20,22,18,16,19,23,27,2,0,1,25,24,26,3,7,11,8,9]⟩
private theorem q0_1_3_check1 : testQ 0 1 3 q0_1_3_row1 = true := by decide
def q0_1_3_row2 : QRow := ⟨0,7,[5,4,6,10,14,18,16,17,13,12,15,19,23,27,24,25,21,20,22,26,30,28,31,35,2,0,1,33,32,34,3,7,11,8,9]⟩
private theorem q0_1_3_check2 : testQ 0 1 3 q0_1_3_row2 = true := by decide
def q0_1_3 : List QRow := [q0_1_3_row0,q0_1_3_row1,q0_1_3_row2]
theorem q0_1_3_valid : q0_1_3.all (testQ 0 1 3) = true := by
  simp only [q0_1_3,List.all_cons,List.all_nil,Bool.true_and,q0_1_3_check0,q0_1_3_check1,q0_1_3_check2]
theorem q0_1_3_coverage : q0_1_3.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
