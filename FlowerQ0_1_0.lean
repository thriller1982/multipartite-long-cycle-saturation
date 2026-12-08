import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_1_0_row0 : QRow := ⟨0,3,[4,7,3,18,16,17,1,0,2,19,15,11,8,10,14,12,13,9,5]⟩
private theorem q0_1_0_check0 : testQ 0 1 0 q0_1_0_row0 = true := by decide
def q0_1_0_row1 : QRow := ⟨0,5,[4,6,10,8,11,7,3,26,24,25,1,0,2,27,23,20,22,18,14,12,15,19,16,17,13,9,5]⟩
private theorem q0_1_0_check1 : testQ 0 1 0 q0_1_0_row1 = true := by decide
def q0_1_0_row2 : QRow := ⟨0,7,[4,6,10,8,11,7,3,34,32,33,1,0,2,35,31,28,30,26,22,20,21,25,24,27,23,19,15,12,14,18,16,17,13,9,5]⟩
private theorem q0_1_0_check2 : testQ 0 1 0 q0_1_0_row2 = true := by decide
def q0_1_0 : List QRow := [q0_1_0_row0,q0_1_0_row1,q0_1_0_row2]
theorem q0_1_0_valid : q0_1_0.all (testQ 0 1 0) = true := by
  simp only [q0_1_0,List.all_cons,List.all_nil,Bool.true_and,q0_1_0_check0,q0_1_0_check1,q0_1_0_check2]
theorem q0_1_0_coverage : q0_1_0.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
