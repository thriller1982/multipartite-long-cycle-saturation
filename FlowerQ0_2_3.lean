import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_2_3_row0 : QRow := ⟨0,3,[5,4,7,3,18,16,19,2,0,1,17,13,9,8,11,15,12,14,10,6]⟩
private theorem q0_2_3_check0 : testQ 0 2 3 q0_2_3_row0 = true := by decide
def q0_2_3_row1 : QRow := ⟨0,5,[5,4,7,3,26,24,27,2,0,1,25,21,17,16,18,22,20,23,19,15,11,8,9,13,12,14,10,6]⟩
private theorem q0_2_3_check1 : testQ 0 2 3 q0_2_3_row1 = true := by decide
def q0_2_3_row2 : QRow := ⟨0,7,[5,4,7,3,34,32,35,2,0,1,33,29,25,24,27,31,28,30,26,22,18,16,17,21,20,23,19,15,11,8,9,13,12,14,10,6]⟩
private theorem q0_2_3_check2 : testQ 0 2 3 q0_2_3_row2 = true := by decide
def q0_2_3 : List QRow := [q0_2_3_row0,q0_2_3_row1,q0_2_3_row2]
theorem q0_2_3_valid : q0_2_3.all (testQ 0 2 3) = true := by
  simp only [q0_2_3,List.all_cons,List.all_nil,Bool.true_and,q0_2_3_check0,q0_2_3_check1,q0_2_3_check2]
theorem q0_2_3_coverage : q0_2_3.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
