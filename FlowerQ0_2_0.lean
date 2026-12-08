import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_2_0_row0 : QRow := ⟨0,3,[5,1,17,16,19,2,0,3,18,14,10,8,9,13,12,15,11,7,4,6]⟩
private theorem q0_2_0_check0 : testQ 0 2 0 q0_2_0_row0 = true := by decide
def q0_2_0_row1 : QRow := ⟨0,5,[5,1,25,24,27,2,0,3,26,22,18,16,19,23,20,21,17,13,9,8,10,14,12,15,11,7,4,6]⟩
private theorem q0_2_0_check1 : testQ 0 2 0 q0_2_0_row1 = true := by decide
def q0_2_0_row2 : QRow := ⟨0,7,[5,1,33,32,35,2,0,3,34,30,26,24,25,29,28,31,27,23,19,16,18,22,20,21,17,13,9,8,10,14,12,15,11,7,4,6]⟩
private theorem q0_2_0_check2 : testQ 0 2 0 q0_2_0_row2 = true := by decide
def q0_2_0 : List QRow := [q0_2_0_row0,q0_2_0_row1,q0_2_0_row2]
theorem q0_2_0_valid : q0_2_0.all (testQ 0 2 0) = true := by
  simp only [q0_2_0,List.all_cons,List.all_nil,Bool.true_and,q0_2_0_check0,q0_2_0_check1,q0_2_0_check2]
theorem q0_2_0_coverage : q0_2_0.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
