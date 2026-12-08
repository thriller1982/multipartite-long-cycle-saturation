import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Same03
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,3,[5,1,17,16,18,3,0,2,19,15,12,14,10,6,4,7,11,8,9]⟩
private theorem h0 : test true 0 3 r0 = true := by decide
private def r1 : Row := ⟨0,5,[5,1,25,24,26,3,0,2,27,23,20,21,17,13,12,15,19,16,18,14,10,6,4,7,11,8,9]⟩
private theorem h1 : test true 0 3 r1 = true := by decide
private def r2 : Row := ⟨0,7,[5,1,33,32,34,3,0,2,35,31,28,29,25,21,20,23,27,24,26,22,18,14,12,13,17,16,19,15,11,7,4,6,10,8,9]⟩
private theorem h2 : test true 0 3 r2 = true := by decide
def rows : List Row := [r0,r1,r2]
theorem keys : rows.map pairKey = expected true := by decide
theorem checked (r : Row) (h : r ∈ rows) : test true 0 3 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
end LongCyclePartite.FlowerCertificates.Same03
