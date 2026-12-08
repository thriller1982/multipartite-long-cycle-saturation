import Odd19Graph

namespace LongCyclePartite.Odd19
def row20 : List Wit := [(21,19,[20,0,10,1,11,2,12,3,13,4,24,9,17,7,15,5,18,8,16,6,21]),(22,19,[20,0,10,1,11,2,12,3,13,4,24,9,19,6,16,8,18,5,15,7,22]),(23,19,[20,0,10,1,11,2,12,3,13,4,24,9,17,7,15,5,18,8,23]),(24,19,[20,0,10,1,11,2,22,7,17,9,19,6,16,8,23,3,13,4,24])]
theorem row20_covers : rowCovers 20 (row20.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 20 [(21,19),(22,19),(23,19),(24,19)] = true
  decide
private theorem cert20_0 : witShape 20 (21,19,[20,0,10,1,11,2,12,3,13,4,24,9,17,7,15,5,18,8,16,6,21]) = true := by decide
private theorem cert20_1 : witShape 20 (22,19,[20,0,10,1,11,2,12,3,13,4,24,9,19,6,16,8,18,5,15,7,22]) = true := by decide
private theorem cert20_2 : witShape 20 (23,19,[20,0,10,1,11,2,12,3,13,4,24,9,17,7,15,5,18,8,23]) = true := by decide
private theorem cert20_3 : witShape 20 (24,19,[20,0,10,1,11,2,22,7,17,9,19,6,16,8,23,3,13,4,24]) = true := by decide
theorem row20_shapes : row20.all (witShape 20) = true := by
  simp only [row20,List.all_cons,List.all_nil,Bool.true_and,cert20_0,cert20_1,cert20_2,cert20_3]
def row21 : List Wit := [(22,19,[21,1,10,0,14,4,24,9,17,7,15,5,18,8,23,3,12,2,22]),(23,19,[21,1,10,0,14,4,13,3,12,2,22,7,17,9,19,6,16,8,23]),(24,19,[21,1,10,0,14,4,13,3,12,2,22,7,15,5,18,8,16,6,19,9,24])]
theorem row21_covers : rowCovers 21 (row21.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 21 [(22,19),(23,19),(24,19)] = true
  decide
private theorem cert21_0 : witShape 21 (22,19,[21,1,10,0,14,4,24,9,17,7,15,5,18,8,23,3,12,2,22]) = true := by decide
private theorem cert21_1 : witShape 21 (23,19,[21,1,10,0,14,4,13,3,12,2,22,7,17,9,19,6,16,8,23]) = true := by decide
private theorem cert21_2 : witShape 21 (24,19,[21,1,10,0,14,4,13,3,12,2,22,7,15,5,18,8,16,6,19,9,24]) = true := by decide
theorem row21_shapes : row21.all (witShape 21) = true := by
  simp only [row21,List.all_cons,List.all_nil,Bool.true_and,cert21_0,cert21_1,cert21_2]
def row22 : List Wit := [(23,19,[22,2,11,1,10,0,20,5,18,8,16,6,19,9,24,4,13,3,23]),(24,19,[22,2,11,1,10,0,14,4,13,3,23,8,18,5,15,7,17,9,24])]
theorem row22_covers : rowCovers 22 (row22.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 22 [(23,19),(24,19)] = true
  decide
private theorem cert22_0 : witShape 22 (23,19,[22,2,11,1,10,0,20,5,18,8,16,6,19,9,24,4,13,3,23]) = true := by decide
private theorem cert22_1 : witShape 22 (24,19,[22,2,11,1,10,0,14,4,13,3,23,8,18,5,15,7,17,9,24]) = true := by decide
theorem row22_shapes : row22.all (witShape 22) = true := by
  simp only [row22,List.all_cons,List.all_nil,Bool.true_and,cert22_0,cert22_1]
def row23 : List Wit := [(24,19,[23,3,12,2,11,1,21,6,19,9,17,7,15,5,20,0,14,4,24])]
theorem row23_covers : rowCovers 23 (row23.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 23 [(24,19)] = true
  decide
private theorem cert23_0 : witShape 23 (24,19,[23,3,12,2,11,1,21,6,19,9,17,7,15,5,20,0,14,4,24]) = true := by decide
theorem row23_shapes : row23.all (witShape 23) = true := by
  simp only [row23,List.all_cons,List.all_nil,Bool.true_and,cert23_0]
def row24 : List Wit := []
theorem row24_covers : rowCovers 24 (row24.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 24 [] = true
  decide
theorem row24_shapes : row24.all (witShape 24) = true := by
  simp only [row24,List.all_cons,List.all_nil,Bool.true_and]

end LongCyclePartite.Odd19
