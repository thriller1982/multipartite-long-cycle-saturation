import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_0_5_row0 : QRow := ⟨0,3,[4,7,3,18,14,12,15,19,16,17,13,9,5,1,0,2,6,10,8,11]⟩
private theorem q0_0_5_check0 : testQ 0 0 5 q0_0_5_row0 = true := by decide
def q0_0_5_row1 : QRow := ⟨0,5,[4,7,3,26,22,20,23,27,24,25,21,17,13,12,15,19,16,18,14,10,6,2,0,1,5,9,8,11]⟩
private theorem q0_0_5_check1 : testQ 0 0 5 q0_0_5_row1 = true := by decide
def q0_0_5_row2 : QRow := ⟨0,7,[4,7,3,34,30,28,31,35,32,33,29,25,21,20,23,27,24,26,22,18,14,12,15,19,16,17,13,9,5,1,0,2,6,10,8,11]⟩
private theorem q0_0_5_check2 : testQ 0 0 5 q0_0_5_row2 = true := by decide
def q0_0_5 : List QRow := [q0_0_5_row0,q0_0_5_row1,q0_0_5_row2]
theorem q0_0_5_valid : q0_0_5.all (testQ 0 0 5) = true := by
  simp only [q0_0_5,List.all_cons,List.all_nil,Bool.true_and,q0_0_5_check0,q0_0_5_check1,q0_0_5_check2]
theorem q0_0_5_coverage : q0_0_5.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
