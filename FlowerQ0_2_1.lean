import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_2_1_row0 : QRow := ⟨0,3,[4,5,9,8,11,7,3,18,16,17,1,0,2,19,15,12,14,10,6]⟩
private theorem q0_2_1_check0 : testQ 0 2 1 q0_2_1_row0 = true := by decide
def q0_2_1_row1 : QRow := ⟨0,5,[4,5,9,8,11,7,3,26,24,25,1,0,2,27,23,19,16,18,22,20,21,17,13,12,14,10,6]⟩
private theorem q0_2_1_check1 : testQ 0 2 1 q0_2_1_row1 = true := by decide
def q0_2_1_row2 : QRow := ⟨0,7,[4,5,9,8,11,7,3,34,32,33,1,0,2,35,31,28,30,26,22,20,21,25,24,27,23,19,15,12,13,17,16,18,14,10,6]⟩
private theorem q0_2_1_check2 : testQ 0 2 1 q0_2_1_row2 = true := by decide
def q0_2_1 : List QRow := [q0_2_1_row0,q0_2_1_row1,q0_2_1_row2]
theorem q0_2_1_valid : q0_2_1.all (testQ 0 2 1) = true := by
  simp only [q0_2_1,List.all_cons,List.all_nil,Bool.true_and,q0_2_1_check0,q0_2_1_check1,q0_2_1_check2]
theorem q0_2_1_coverage : q0_2_1.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
