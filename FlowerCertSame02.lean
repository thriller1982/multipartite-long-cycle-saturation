import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Same02
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,3,[7,3,18,16,17,1,0,2,19,15,11,8,9,13,12,14,10,6,4]⟩
private theorem h0 : test true 0 2 r0 = true := by decide
private def r1 : Row := ⟨0,5,[4,6,10,8,11,7,3,26,24,25,1,0,2,27,23,20,22,18,14,12,15,19,16,17,13,9,5]⟩
private theorem h1 : test true 0 2 r1 = true := by decide
private def r2 : Row := ⟨0,7,[4,6,10,8,11,7,3,34,32,33,1,0,2,35,31,28,30,26,22,20,21,25,24,27,23,19,15,12,14,18,16,17,13,9,5]⟩
private theorem h2 : test true 0 2 r2 = true := by decide
def rows : List Row := [r0,r1,r2]
theorem keys : rows.map pairKey = expected true := by decide
theorem checked (r : Row) (h : r ∈ rows) : test true 0 2 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
end LongCyclePartite.FlowerCertificates.Same02
