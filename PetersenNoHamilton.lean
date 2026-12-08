import PetersenData
namespace LongCyclePartite
namespace SparseTransfer
namespace Petersen
open Alternating (enum enum_mem)
open FinCycleCheck

set_option maxHeartbeats 500000 in
private theorem no0 : canCloseList neighbors 0 9 0 [0] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no1 : canCloseList neighbors 1 9 1 [1] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no2 : canCloseList neighbors 2 9 2 [2] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no3 : canCloseList neighbors 3 9 3 [3] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no4 : canCloseList neighbors 4 9 4 [4] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no5 : canCloseList neighbors 5 9 5 [5] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no6 : canCloseList neighbors 6 9 6 [6] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no7 : canCloseList neighbors 7 9 7 [7] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no8 : canCloseList neighbors 8 9 8 [8] = false := by decide
set_option maxHeartbeats 500000 in
private theorem no9 : canCloseList neighbors 9 9 9 [9] = false := by decide

theorem no_hamilton : ¬longCycle adj 10 := by
  have no : ¬longCycle (fun x y => y ∈ neighbors x) 10 := by
    apply FinCycleCheck.forbids_list
    intro x
    rcases ten_cases x with h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact no0
    · rw [h]; exact no1
    · rw [h]; exact no2
    · rw [h]; exact no3
    · rw [h]; exact no4
    · rw [h]; exact no5
    · rw [h]; exact no6
    · rw [h]; exact no7
    · rw [h]; exact no8
    · rw [h]; exact no9
  intro hc
  apply no
  obtain ⟨p,x,y,nd,ch,hx,hy,cl,l,m⟩ := hc
  refine ⟨p,x,y,nd,?_,hx,hy,neighbor_adj.mpr cl,l,m⟩
  simpa using chain_map id (fun e => neighbor_adj.mpr e) p ch
#print axioms no_hamilton

end Petersen
end SparseTransfer
end LongCyclePartite