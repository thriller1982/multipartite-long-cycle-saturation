import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Same23
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,3,[5,1,0,3,7,11,15,12,13,9,8,10,14,18,16,19,2,6,4]⟩
private theorem h0 : test true 2 3 r0 = true := by decide
private def r1 : Row := ⟨0,5,[7,3,0,1,5,4,6,2,27,24,26,22,18,16,17,21,20,23,19,15,11,8,10,14,12,13,9]⟩
private theorem h1 : test true 2 3 r1 = true := by decide
private def r2 : Row := ⟨0,7,[5,1,0,3,7,11,15,12,13,9,8,10,14,18,22,20,21,17,16,19,23,27,31,28,29,25,24,26,30,34,32,35,2,6,4]⟩
private theorem h2 : test true 2 3 r2 = true := by decide
def rows : List Row := [r0,r1,r2]
theorem keys : rows.map pairKey = expected true := by decide
theorem checked (r : Row) (h : r ∈ rows) : test true 2 3 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
end LongCyclePartite.FlowerCertificates.Same23
