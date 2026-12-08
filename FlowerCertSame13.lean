import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Same13
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,3,[5,4,7,3,18,16,19,2,0,1,17,13,9,8,11,15,12,14,10,6]⟩
private theorem h0 : test true 1 3 r0 = true := by decide
private def r1 : Row := ⟨0,5,[5,4,7,3,26,24,27,2,0,1,25,21,17,16,18,22,20,23,19,15,11,8,9,13,12,14,10,6]⟩
private theorem h1 : test true 1 3 r1 = true := by decide
private def r2 : Row := ⟨0,7,[5,4,7,3,34,32,35,2,0,1,33,29,25,24,27,31,28,30,26,22,18,16,17,21,20,23,19,15,11,8,9,13,12,14,10,6]⟩
private theorem h2 : test true 1 3 r2 = true := by decide
def rows : List Row := [r0,r1,r2]
theorem keys : rows.map pairKey = expected true := by decide
theorem checked (r : Row) (h : r ∈ rows) : test true 1 3 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
end LongCyclePartite.FlowerCertificates.Same13
