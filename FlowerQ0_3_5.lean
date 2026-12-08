import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_3_5_row0 : QRow := ⟨0,3,[7,3,0,1,5,4,6,2,19,16,18,14,10,8,9,13,12,15,11]⟩
private theorem q0_3_5_check0 : testQ 0 3 5 q0_3_5_row0 = true := by decide
def q0_3_5_row1 : QRow := ⟨0,5,[7,3,0,1,5,4,6,2,27,24,26,22,18,16,19,23,20,21,17,13,9,8,10,14,12,15,11]⟩
private theorem q0_3_5_check1 : testQ 0 3 5 q0_3_5_row1 = true := by decide
def q0_3_5_row2 : QRow := ⟨0,7,[7,3,0,1,5,4,6,2,35,32,34,30,26,24,25,29,28,31,27,23,19,16,17,21,20,22,18,14,10,8,9,13,12,15,11]⟩
private theorem q0_3_5_check2 : testQ 0 3 5 q0_3_5_row2 = true := by decide
def q0_3_5 : List QRow := [q0_3_5_row0,q0_3_5_row1,q0_3_5_row2]
theorem q0_3_5_valid : q0_3_5.all (testQ 0 3 5) = true := by
  simp only [q0_3_5,List.all_cons,List.all_nil,Bool.true_and,q0_3_5_check0,q0_3_5_check1,q0_3_5_check2]
theorem q0_3_5_coverage : q0_3_5.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
