import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_3_2_row0 : QRow := ⟨0,3,[4,6,10,14,18,16,17,13,12,15,19,2,0,1,5,9,8,11,7]⟩
private theorem q0_3_2_check0 : testQ 0 3 2 q0_3_2_row0 = true := by decide
def q0_3_2_row1 : QRow := ⟨0,5,[4,6,10,14,18,16,19,15,12,13,17,21,25,24,26,22,20,23,27,2,0,1,5,9,8,11,7]⟩
private theorem q0_3_2_check1 : testQ 0 3 2 q0_3_2_row1 = true := by decide
def q0_3_2_row2 : QRow := ⟨0,7,[4,6,10,14,18,16,17,13,12,15,19,23,27,24,25,21,20,22,26,30,34,32,33,29,28,31,35,2,0,1,5,9,8,11,7]⟩
private theorem q0_3_2_check2 : testQ 0 3 2 q0_3_2_row2 = true := by decide
def q0_3_2 : List QRow := [q0_3_2_row0,q0_3_2_row1,q0_3_2_row2]
theorem q0_3_2_valid : q0_3_2.all (testQ 0 3 2) = true := by
  simp only [q0_3_2,List.all_cons,List.all_nil,Bool.true_and,q0_3_2_check0,q0_3_2_check1,q0_3_2_check2]
theorem q0_3_2_coverage : q0_3_2.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
