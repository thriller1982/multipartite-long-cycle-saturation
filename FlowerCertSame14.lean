import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Same14
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,3,[6,2,19,15,12,14,18,16,17,13,9,5,1,0,3,7,11,8,10]⟩
private theorem h0 : test true 1 4 r0 = true := by decide
private def r1 : Row := ⟨0,5,[6,2,27,23,20,22,26,24,25,21,17,13,12,14,18,16,19,15,11,7,3,0,1,5,9,8,10]⟩
private theorem h1 : test true 1 4 r1 = true := by decide
private def r2 : Row := ⟨0,7,[6,2,35,31,28,30,34,32,33,29,25,21,20,23,27,24,26,22,18,14,12,15,19,16,17,13,9,5,1,0,3,7,11,8,10]⟩
private theorem h2 : test true 1 4 r2 = true := by decide
def rows : List Row := [r0,r1,r2]
theorem keys : rows.map pairKey = expected true := by decide
theorem checked (r : Row) (h : r ∈ rows) : test true 1 4 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
end LongCyclePartite.FlowerCertificates.Same14
