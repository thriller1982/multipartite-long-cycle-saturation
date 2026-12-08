import FlowerQModel

namespace LongCyclePartite.FlowerCertificates

def q0_0_4_row0 : QRow := ⟨0,3,[4,6,2,0,3,7,11,8,9,5,1,17,13,12,15,19,16,18,14,10]⟩
private theorem q0_0_4_check0 : testQ 0 0 4 q0_0_4_row0 = true := by decide
def q0_0_4_row1 : QRow := ⟨0,5,[4,6,2,0,1,5,9,8,11,7,3,26,22,20,23,27,24,25,21,17,13,12,15,19,16,18,14,10]⟩
private theorem q0_0_4_check1 : testQ 0 0 4 q0_0_4_row1 = true := by decide
def q0_0_4_row2 : QRow := ⟨0,7,[4,6,2,0,1,5,9,8,11,7,3,34,30,28,31,35,32,33,29,25,21,20,22,26,24,27,23,19,15,12,13,17,16,18,14,10]⟩
private theorem q0_0_4_check2 : testQ 0 0 4 q0_0_4_row2 = true := by decide
def q0_0_4 : List QRow := [q0_0_4_row0,q0_0_4_row1,q0_0_4_row2]
theorem q0_0_4_valid : q0_0_4.all (testQ 0 0 4) = true := by
  simp only [q0_0_4,List.all_cons,List.all_nil,Bool.true_and,q0_0_4_check0,q0_0_4_check1,q0_0_4_check2]
theorem q0_0_4_coverage : q0_0_4.map qPairKey = expectedQ 0 := by decide

end LongCyclePartite.FlowerCertificates
