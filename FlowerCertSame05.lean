import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Same05
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,3,[7,3,18,16,17,1,0,2,19,15,11,8,9,13,12,14,10,6,4]⟩
private theorem h0 : test true 0 5 r0 = true := by decide
private def r1 : Row := ⟨0,5,[5,9,13,17,16,19,15,12,14,18,22,20,23,27,2,0,1,25,24,26,3,7,4,6,10,8,11]⟩
private theorem h1 : test true 0 5 r1 = true := by decide
private def r2 : Row := ⟨0,7,[5,9,13,17,16,18,14,12,15,19,23,27,24,25,21,20,22,26,30,28,31,35,2,0,1,33,32,34,3,7,4,6,10,8,11]⟩
private theorem h2 : test true 0 5 r2 = true := by decide
def rows : List Row := [r0,r1,r2]
theorem keys : rows.map pairKey = expected true := by decide
theorem checked (r : Row) (h : r ∈ rows) : test true 0 5 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
end LongCyclePartite.FlowerCertificates.Same05
