import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Same01
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,3,[4,7,3,18,16,17,1,0,2,19,15,11,8,10,14,12,13,9,5]⟩
private theorem h0 : test true 0 1 r0 = true := by decide
private def r1 : Row := ⟨0,5,[4,7,3,26,24,25,1,0,2,27,23,19,16,17,21,20,22,18,14,10,8,11,15,12,13,9,5]⟩
private theorem h1 : test true 0 1 r1 = true := by decide
private def r2 : Row := ⟨0,7,[4,7,3,34,32,33,1,0,2,35,31,27,24,26,30,28,29,25,21,17,16,19,23,20,22,18,14,10,8,11,15,12,13,9,5]⟩
private theorem h2 : test true 0 1 r2 = true := by decide
def rows : List Row := [r0,r1,r2]
theorem keys : rows.map pairKey = expected true := by decide
theorem checked (r : Row) (h : r ∈ rows) : test true 0 1 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
end LongCyclePartite.FlowerCertificates.Same01
