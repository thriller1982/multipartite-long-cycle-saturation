import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_2_4_row0 : QRow := ⟨0,3,[6,4,5,9,13,12,15,19,2,0,1,17,16,18,3,7,11,8,10]⟩
private theorem q0_2_4_check0 : testQ 0 2 4 q0_2_4_row0 = true := by decide
def q0_2_4_row1 : QRow := ⟨0,5,[6,4,5,9,13,17,16,19,15,12,14,18,22,20,23,27,2,0,1,25,24,26,3,7,11,8,10]⟩
private theorem q0_2_4_check1 : testQ 0 2 4 q0_2_4_row1 = true := by decide
def q0_2_4_row2 : QRow := ⟨0,7,[6,4,5,9,13,17,16,18,14,12,15,19,23,27,24,25,21,20,22,26,30,28,31,35,2,0,1,33,32,34,3,7,11,8,10]⟩
private theorem q0_2_4_check2 : testQ 0 2 4 q0_2_4_row2 = true := by decide
def q0_2_4 : List QRow := [q0_2_4_row0,q0_2_4_row1,q0_2_4_row2]
theorem q0_2_4_valid : q0_2_4.all (testQ 0 2 4) = true := by
  simp only [q0_2_4,List.all_cons,List.all_nil,Bool.true_and,q0_2_4_check0,q0_2_4_check1,q0_2_4_check2]
theorem q0_2_4_coverage : q0_2_4.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
