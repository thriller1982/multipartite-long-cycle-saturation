import Odd19Graph

namespace LongCyclePartite.Odd19
def row15 : List Wit := [(16,19,[15,5,18,8,23,3,12,2,11,1,10,0,14,4,24,9,19,6,16]),(17,19,[15,5,18,8,16,6,19,9,24,4,14,0,10,1,11,2,22,7,17]),(18,19,[15,5,20,0,10,1,11,2,12,3,13,4,24,9,19,6,16,8,18]),(19,19,[15,5,18,8,16,6,21,1,10,0,14,4,13,3,12,2,22,7,17,9,19]),(20,19,[15,5,18,8,16,6,19,9,17,7,22,2,12,3,13,4,14,0,20]),(21,19,[15,5,18,8,16,6,19,9,17,7,22,2,12,3,13,4,14,0,10,1,21]),(22,19,[15,5,18,8,16,6,21,1,11,2,12,3,13,4,24,9,17,7,22]),(23,19,[15,5,18,8,16,6,19,9,17,7,22,2,11,1,10,0,14,4,13,3,23]),(24,19,[15,5,18,8,16,6,19,9,17,7,22,2,11,1,10,0,14,4,24])]
theorem row15_covers : rowCovers 15 (row15.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 15 [(16,19),(17,19),(18,19),(19,19),(20,19),(21,19),(22,19),(23,19),(24,19)] = true
  decide
private theorem cert15_0 : witShape 15 (16,19,[15,5,18,8,23,3,12,2,11,1,10,0,14,4,24,9,19,6,16]) = true := by decide
private theorem cert15_1 : witShape 15 (17,19,[15,5,18,8,16,6,19,9,24,4,14,0,10,1,11,2,22,7,17]) = true := by decide
private theorem cert15_2 : witShape 15 (18,19,[15,5,20,0,10,1,11,2,12,3,13,4,24,9,19,6,16,8,18]) = true := by decide
private theorem cert15_3 : witShape 15 (19,19,[15,5,18,8,16,6,21,1,10,0,14,4,13,3,12,2,22,7,17,9,19]) = true := by decide
private theorem cert15_4 : witShape 15 (20,19,[15,5,18,8,16,6,19,9,17,7,22,2,12,3,13,4,14,0,20]) = true := by decide
private theorem cert15_5 : witShape 15 (21,19,[15,5,18,8,16,6,19,9,17,7,22,2,12,3,13,4,14,0,10,1,21]) = true := by decide
private theorem cert15_6 : witShape 15 (22,19,[15,5,18,8,16,6,21,1,11,2,12,3,13,4,24,9,17,7,22]) = true := by decide
private theorem cert15_7 : witShape 15 (23,19,[15,5,18,8,16,6,19,9,17,7,22,2,11,1,10,0,14,4,13,3,23]) = true := by decide
private theorem cert15_8 : witShape 15 (24,19,[15,5,18,8,16,6,19,9,17,7,22,2,11,1,10,0,14,4,24]) = true := by decide
theorem row15_shapes : row15.all (witShape 15) = true := by
  simp only [row15,List.all_cons,List.all_nil,Bool.true_and,cert15_0,cert15_1,cert15_2,cert15_3,cert15_4,cert15_5,cert15_6,cert15_7,cert15_8]
def row16 : List Wit := [(17,19,[16,6,19,9,24,4,13,3,12,2,11,1,10,0,20,5,15,7,17]),(18,19,[16,6,19,9,17,7,15,5,20,0,10,1,11,2,12,3,23,8,18]),(19,19,[16,6,21,1,10,0,14,4,13,3,23,8,18,5,15,7,17,9,19]),(20,19,[16,6,19,9,17,7,15,5,18,8,23,3,12,2,11,1,10,0,20]),(21,19,[16,6,19,9,17,7,15,5,18,8,23,3,13,4,14,0,10,1,21]),(22,19,[16,6,19,9,17,7,15,5,18,8,23,3,13,4,14,0,10,1,11,2,22]),(23,19,[16,6,19,9,17,7,22,2,12,3,13,4,14,0,20,5,18,8,23]),(24,19,[16,6,19,9,17,7,15,5,18,8,23,3,12,2,11,1,10,0,14,4,24])]
theorem row16_covers : rowCovers 16 (row16.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 16 [(17,19),(18,19),(19,19),(20,19),(21,19),(22,19),(23,19),(24,19)] = true
  decide
private theorem cert16_0 : witShape 16 (17,19,[16,6,19,9,24,4,13,3,12,2,11,1,10,0,20,5,15,7,17]) = true := by decide
private theorem cert16_1 : witShape 16 (18,19,[16,6,19,9,17,7,15,5,20,0,10,1,11,2,12,3,23,8,18]) = true := by decide
private theorem cert16_2 : witShape 16 (19,19,[16,6,21,1,10,0,14,4,13,3,23,8,18,5,15,7,17,9,19]) = true := by decide
private theorem cert16_3 : witShape 16 (20,19,[16,6,19,9,17,7,15,5,18,8,23,3,12,2,11,1,10,0,20]) = true := by decide
private theorem cert16_4 : witShape 16 (21,19,[16,6,19,9,17,7,15,5,18,8,23,3,13,4,14,0,10,1,21]) = true := by decide
private theorem cert16_5 : witShape 16 (22,19,[16,6,19,9,17,7,15,5,18,8,23,3,13,4,14,0,10,1,11,2,22]) = true := by decide
private theorem cert16_6 : witShape 16 (23,19,[16,6,19,9,17,7,22,2,12,3,13,4,14,0,20,5,18,8,23]) = true := by decide
private theorem cert16_7 : witShape 16 (24,19,[16,6,19,9,17,7,15,5,18,8,23,3,12,2,11,1,10,0,14,4,24]) = true := by decide
theorem row16_shapes : row16.all (witShape 16) = true := by
  simp only [row16,List.all_cons,List.all_nil,Bool.true_and,cert16_0,cert16_1,cert16_2,cert16_3,cert16_4,cert16_5,cert16_6,cert16_7]
def row17 : List Wit := [(18,19,[17,7,15,5,20,0,10,1,11,2,12,3,13,4,24,9,19,6,16,8,18]),(19,19,[17,7,15,5,18,8,16,6,21,1,11,2,12,3,13,4,24,9,19]),(20,19,[17,7,15,5,18,8,16,6,19,9,24,4,13,3,12,2,11,1,10,0,20]),(21,19,[17,7,15,5,18,8,16,6,19,9,24,4,13,3,12,2,11,1,21]),(22,19,[17,7,15,5,18,8,16,6,19,9,24,4,14,0,10,1,11,2,22]),(23,19,[17,7,15,5,18,8,16,6,19,9,24,4,14,0,10,1,11,2,12,3,23]),(24,19,[17,7,15,5,18,8,23,3,13,4,14,0,10,1,21,6,19,9,24])]
theorem row17_covers : rowCovers 17 (row17.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 17 [(18,19),(19,19),(20,19),(21,19),(22,19),(23,19),(24,19)] = true
  decide
private theorem cert17_0 : witShape 17 (18,19,[17,7,15,5,20,0,10,1,11,2,12,3,13,4,24,9,19,6,16,8,18]) = true := by decide
private theorem cert17_1 : witShape 17 (19,19,[17,7,15,5,18,8,16,6,21,1,11,2,12,3,13,4,24,9,19]) = true := by decide
private theorem cert17_2 : witShape 17 (20,19,[17,7,15,5,18,8,16,6,19,9,24,4,13,3,12,2,11,1,10,0,20]) = true := by decide
private theorem cert17_3 : witShape 17 (21,19,[17,7,15,5,18,8,16,6,19,9,24,4,13,3,12,2,11,1,21]) = true := by decide
private theorem cert17_4 : witShape 17 (22,19,[17,7,15,5,18,8,16,6,19,9,24,4,14,0,10,1,11,2,22]) = true := by decide
private theorem cert17_5 : witShape 17 (23,19,[17,7,15,5,18,8,16,6,19,9,24,4,14,0,10,1,11,2,12,3,23]) = true := by decide
private theorem cert17_6 : witShape 17 (24,19,[17,7,15,5,18,8,23,3,13,4,14,0,10,1,21,6,19,9,24]) = true := by decide
theorem row17_shapes : row17.all (witShape 17) = true := by
  simp only [row17,List.all_cons,List.all_nil,Bool.true_and,cert17_0,cert17_1,cert17_2,cert17_3,cert17_4,cert17_5,cert17_6]
def row18 : List Wit := [(19,19,[18,8,16,6,21,1,10,0,14,4,13,3,12,2,22,7,17,9,19]),(20,19,[18,8,16,6,19,9,24,4,14,0,10,1,11,2,22,7,15,5,20]),(21,19,[18,8,16,6,19,9,17,7,15,5,20,0,14,4,13,3,12,2,11,1,21]),(22,19,[18,8,16,6,19,9,17,7,15,5,20,0,14,4,13,3,12,2,22]),(23,19,[18,8,16,6,19,9,17,7,15,5,20,0,10,1,11,2,12,3,23]),(24,19,[18,8,16,6,19,9,17,7,15,5,20,0,10,1,11,2,12,3,13,4,24])]
theorem row18_covers : rowCovers 18 (row18.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 18 [(19,19),(20,19),(21,19),(22,19),(23,19),(24,19)] = true
  decide
private theorem cert18_0 : witShape 18 (19,19,[18,8,16,6,21,1,10,0,14,4,13,3,12,2,22,7,17,9,19]) = true := by decide
private theorem cert18_1 : witShape 18 (20,19,[18,8,16,6,19,9,24,4,14,0,10,1,11,2,22,7,15,5,20]) = true := by decide
private theorem cert18_2 : witShape 18 (21,19,[18,8,16,6,19,9,17,7,15,5,20,0,14,4,13,3,12,2,11,1,21]) = true := by decide
private theorem cert18_3 : witShape 18 (22,19,[18,8,16,6,19,9,17,7,15,5,20,0,14,4,13,3,12,2,22]) = true := by decide
private theorem cert18_4 : witShape 18 (23,19,[18,8,16,6,19,9,17,7,15,5,20,0,10,1,11,2,12,3,23]) = true := by decide
private theorem cert18_5 : witShape 18 (24,19,[18,8,16,6,19,9,17,7,15,5,20,0,10,1,11,2,12,3,13,4,24]) = true := by decide
theorem row18_shapes : row18.all (witShape 18) = true := by
  simp only [row18,List.all_cons,List.all_nil,Bool.true_and,cert18_0,cert18_1,cert18_2,cert18_3,cert18_4,cert18_5]
def row19 : List Wit := [(20,19,[19,9,17,7,15,5,18,8,16,6,21,1,11,2,12,3,13,4,14,0,20]),(21,19,[19,9,17,7,15,5,20,0,10,1,11,2,12,3,23,8,16,6,21]),(22,19,[19,9,17,7,15,5,18,8,16,6,21,1,10,0,14,4,13,3,12,2,22]),(23,19,[19,9,17,7,15,5,18,8,16,6,21,1,10,0,14,4,13,3,23]),(24,19,[19,9,17,7,15,5,18,8,16,6,21,1,11,2,12,3,13,4,24])]
theorem row19_covers : rowCovers 19 (row19.map fun w => (w.1,w.2.1)) = true := by
  change rowCovers 19 [(20,19),(21,19),(22,19),(23,19),(24,19)] = true
  decide
private theorem cert19_0 : witShape 19 (20,19,[19,9,17,7,15,5,18,8,16,6,21,1,11,2,12,3,13,4,14,0,20]) = true := by decide
private theorem cert19_1 : witShape 19 (21,19,[19,9,17,7,15,5,20,0,10,1,11,2,12,3,23,8,16,6,21]) = true := by decide
private theorem cert19_2 : witShape 19 (22,19,[19,9,17,7,15,5,18,8,16,6,21,1,10,0,14,4,13,3,12,2,22]) = true := by decide
private theorem cert19_3 : witShape 19 (23,19,[19,9,17,7,15,5,18,8,16,6,21,1,10,0,14,4,13,3,23]) = true := by decide
private theorem cert19_4 : witShape 19 (24,19,[19,9,17,7,15,5,18,8,16,6,21,1,11,2,12,3,13,4,24]) = true := by decide
theorem row19_shapes : row19.all (witShape 19) = true := by
  simp only [row19,List.all_cons,List.all_nil,Bool.true_and,cert19_0,cert19_1,cert19_2,cert19_3,cert19_4]

end LongCyclePartite.Odd19
