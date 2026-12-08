import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Same45
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,3,[7,3,18,16,17,1,5,4,6,2,19,15,11,8,9,13,12,14,10]⟩
private theorem h0 : test true 4 5 r0 = true := by decide
private def r1 : Row := ⟨0,5,[7,3,26,24,27,2,0,1,25,21,17,16,19,23,20,22,18,14,10,8,11,15,12,13,9,5,4,6]⟩
private theorem h1 : test true 4 5 r1 = true := by decide
private def r2 : Row := ⟨0,7,[7,3,34,32,35,2,0,1,33,29,25,24,27,31,28,30,26,22,18,16,17,21,20,23,19,15,11,8,10,14,12,13,9,5,4,6]⟩
private theorem h2 : test true 4 5 r2 = true := by decide
def rows : List Row := [r0,r1,r2]
theorem keys : rows.map pairKey = expected true := by decide
theorem checked (r : Row) (h : r ∈ rows) : test true 4 5 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
end LongCyclePartite.FlowerCertificates.Same45
