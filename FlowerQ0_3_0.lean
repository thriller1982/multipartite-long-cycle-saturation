import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_3_0_row0 : QRow := ⟨0,3,[5,1,17,16,18,3,0,2,19,15,11,8,9,13,12,14,10,6,4,7]⟩
private theorem q0_3_0_check0 : testQ 0 3 0 q0_3_0_row0 = true := by decide
def q0_3_0_row1 : QRow := ⟨0,5,[5,1,25,24,27,2,0,3,26,22,18,16,17,21,20,23,19,15,11,8,9,13,12,14,10,6,4,7]⟩
private theorem q0_3_0_check1 : testQ 0 3 0 q0_3_0_row1 = true := by decide
def q0_3_0_row2 : QRow := ⟨0,7,[5,1,33,32,35,2,0,3,34,30,26,24,25,29,28,31,27,23,19,16,18,22,20,21,17,13,9,8,11,15,12,14,10,6,4,7]⟩
private theorem q0_3_0_check2 : testQ 0 3 0 q0_3_0_row2 = true := by decide
def q0_3_0 : List QRow := [q0_3_0_row0,q0_3_0_row1,q0_3_0_row2]
theorem q0_3_0_valid : q0_3_0.all (testQ 0 3 0) = true := by
  simp only [q0_3_0,List.all_cons,List.all_nil,Bool.true_and,q0_3_0_check0,q0_3_0_check1,q0_3_0_check2]
theorem q0_3_0_coverage : q0_3_0.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
