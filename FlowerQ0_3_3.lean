import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_3_3_row0 : QRow := ⟨0,3,[5,4,6,2,19,16,18,3,0,1,17,13,9,8,10,14,12,15,11,7]⟩
private theorem q0_3_3_check0 : testQ 0 3 3 q0_3_3_row0 = true := by decide
def q0_3_3_row1 : QRow := ⟨0,5,[5,4,6,2,27,24,26,3,0,1,25,21,17,16,19,23,20,22,18,14,10,8,9,13,12,15,11,7]⟩
private theorem q0_3_3_check1 : testQ 0 3 3 q0_3_3_row1 = true := by decide
def q0_3_3_row2 : QRow := ⟨0,7,[5,4,6,2,35,32,34,3,0,1,33,29,25,24,27,31,28,30,26,22,18,16,19,23,20,21,17,13,9,8,10,14,12,15,11,7]⟩
private theorem q0_3_3_check2 : testQ 0 3 3 q0_3_3_row2 = true := by decide
def q0_3_3 : List QRow := [q0_3_3_row0,q0_3_3_row1,q0_3_3_row2]
theorem q0_3_3_valid : q0_3_3.all (testQ 0 3 3) = true := by
  simp only [q0_3_3,List.all_cons,List.all_nil,Bool.true_and,q0_3_3_check0,q0_3_3_check1,q0_3_3_check2]
theorem q0_3_3_coverage : q0_3_3.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
