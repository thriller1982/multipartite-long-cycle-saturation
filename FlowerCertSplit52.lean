import FlowerCertificateModel
namespace LongCyclePartite.FlowerCertificates.Split52
open LongCyclePartite.FlowerCertificates
private def r0 : Row := ⟨0,2,[8,9,13,12,14,10,6,4,7,3,18,16,17,1,0,2,19,15,11]⟩
private theorem h0 : test false 5 2 r0 = true := by decide
private def r1 : Row := ⟨0,4,[7,3,0,1,5,4,6,2,27,24,26,22,18,16,19,23,20,21,17,13,9,8,10,14,12,15,11]⟩
private theorem h1 : test false 5 2 r1 = true := by decide
private def r2 : Row := ⟨0,6,[8,9,13,12,14,10,6,4,7,3,34,32,33,1,0,2,35,31,27,24,26,30,28,29,25,21,17,16,18,22,20,23,19,15,11]⟩
private theorem h2 : test false 5 2 r2 = true := by decide
private def r3 : Row := ⟨1,1,[7,4,5,1,0,3,18,16,17,13,9,8,11,15,19,2,6,10,14,12]⟩
private theorem h3 : test false 5 2 r3 = true := by decide
private def r4 : Row := ⟨1,3,[7,4,5,1,0,3,26,22,18,16,17,13,9,8,11,15,19,23,20,21,25,24,27,2,6,10,14,12]⟩
private theorem h4 : test false 5 2 r4 = true := by decide
private def r5 : Row := ⟨1,5,[7,4,5,1,0,3,34,30,28,31,27,24,26,22,18,16,17,13,9,8,11,15,19,23,20,21,25,29,33,32,35,2,6,10,14,12]⟩
private theorem h5 : test false 5 2 r5 = true := by decide
private def r6 : Row := ⟨1,7,[7,4,5,1,0,3,42,38,36,39,35,32,34,30,28,31,27,24,26,22,18,16,17,13,9,8,11,15,19,23,20,21,25,29,33,37,41,40,43,2,6,10,14,12]⟩
private theorem h6 : test false 5 2 r6 = true := by decide
private def r7 : Row := ⟨2,2,[11,15,19,23,27,2,0,1,25,24,26,3,7,4,5,9,8,10,14,12,13,17,21,20,22,18,16]⟩
private theorem h7 : test false 5 2 r7 = true := by decide
private def r8 : Row := ⟨2,4,[11,8,9,13,17,21,25,29,28,30,26,24,27,31,35,2,0,1,33,32,34,3,7,4,6,10,14,12,15,19,23,20,22,18,16]⟩
private theorem h8 : test false 5 2 r8 = true := by decide
private def r9 : Row := ⟨2,6,[11,8,10,14,18,22,26,30,28,31,27,24,25,29,33,37,36,38,34,32,35,39,43,2,0,1,41,40,42,3,7,4,5,9,13,12,15,19,23,20,21,17,16]⟩
private theorem h9 : test false 5 2 r9 = true := by decide
private def r10 : Row := ⟨3,1,[11,8,10,6,4,7,3,26,22,20,21,25,24,27,2,0,1,5,9,13,17,16,18,14,12,15,19,23]⟩
private theorem h10 : test false 5 2 r10 = true := by decide
private def r11 : Row := ⟨3,3,[11,8,9,13,17,16,18,22,20,21,25,29,28,30,26,24,27,31,35,2,0,1,33,32,34,3,7,4,6,10,14,12,15,19,23]⟩
private theorem h11 : test false 5 2 r11 = true := by decide
private def r12 : Row := ⟨3,5,[11,8,10,14,18,16,17,21,20,22,26,30,28,31,27,24,25,29,33,37,36,38,34,32,35,39,43,2,0,1,41,40,42,3,7,4,5,9,13,12,15,19,23]⟩
private theorem h12 : test false 5 2 r12 = true := by decide
private def r13 : Row := ⟨3,7,[11,8,9,13,17,16,18,22,20,21,25,29,28,31,27,24,26,30,34,38,36,39,35,32,33,37,41,45,44,46,42,40,43,47,51,2,0,1,49,48,50,3,7,4,6,10,14,12,15,19,23]⟩
private theorem h13 : test false 5 2 r13 = true := by decide
private def r14 : Row := ⟨4,2,[11,15,19,23,27,31,35,2,0,1,33,32,34,3,7,4,5,9,8,10,14,12,13,17,16,18,22,20,21,25,29,28,30,26,24]⟩
private theorem h14 : test false 5 2 r14 = true := by decide
private def r15 : Row := ⟨4,4,[11,8,9,13,17,16,18,22,20,21,25,29,33,37,36,38,34,32,35,39,43,2,0,1,41,40,42,3,7,4,6,10,14,12,15,19,23,27,31,28,30,26,24]⟩
private theorem h15 : test false 5 2 r15 = true := by decide
private def r16 : Row := ⟨4,6,[11,8,10,14,18,16,17,21,20,22,26,30,34,38,36,39,35,32,33,37,41,45,44,46,42,40,43,47,51,2,0,1,49,48,50,3,7,4,5,9,13,12,15,19,23,27,31,28,29,25,24]⟩
private theorem h16 : test false 5 2 r16 = true := by decide
private def r17 : Row := ⟨5,1,[7,4,5,1,0,3,34,32,33,29,25,24,27,31,35,2,6,10,14,12,13,9,8,11,15,19,23,20,21,17,16,18,22,26,30,28]⟩
private theorem h17 : test false 5 2 r17 = true := by decide
private def r18 : Row := ⟨5,3,[11,8,9,13,17,16,18,22,20,21,25,24,26,30,28,29,33,37,36,38,34,32,35,39,43,2,0,1,41,40,42,3,7,4,6,10,14,12,15,19,23,27,31]⟩
private theorem h18 : test false 5 2 r18 = true := by decide
private def r19 : Row := ⟨5,5,[11,8,10,14,18,16,17,21,20,22,26,24,25,29,28,30,34,38,36,39,35,32,33,37,41,45,44,46,42,40,43,47,51,2,0,1,49,48,50,3,7,4,5,9,13,12,15,19,23,27,31]⟩
private theorem h19 : test false 5 2 r19 = true := by decide
private def r20 : Row := ⟨5,7,[11,8,9,13,17,16,18,22,20,21,25,24,26,30,28,29,33,37,36,39,35,32,34,38,42,46,44,47,43,40,41,45,49,53,52,54,50,48,51,55,59,2,0,1,57,56,58,3,7,4,6,10,14,12,15,19,23,27,31]⟩
private theorem h20 : test false 5 2 r20 = true := by decide
private def r21 : Row := ⟨6,2,[11,15,19,23,27,31,35,39,43,2,0,1,41,40,42,3,7,4,5,9,8,10,14,12,13,17,16,18,22,20,21,25,24,26,30,28,29,33,37,36,38,34,32]⟩
private theorem h21 : test false 5 2 r21 = true := by decide
private def r22 : Row := ⟨6,4,[11,8,9,13,17,16,18,22,20,21,25,24,26,30,28,29,33,37,41,45,44,46,42,40,43,47,51,2,0,1,49,48,50,3,7,4,6,10,14,12,15,19,23,27,31,35,39,36,38,34,32]⟩
private theorem h22 : test false 5 2 r22 = true := by decide
private def r23 : Row := ⟨6,6,[11,8,10,14,18,16,17,21,20,22,26,24,25,29,28,30,34,38,42,46,44,47,43,40,41,45,49,53,52,54,50,48,51,55,59,2,0,1,57,56,58,3,7,4,5,9,13,12,15,19,23,27,31,35,39,36,37,33,32]⟩
private theorem h23 : test false 5 2 r23 = true := by decide
private def r24 : Row := ⟨7,1,[7,4,5,1,0,3,42,40,41,37,33,32,35,39,43,2,6,10,14,12,15,11,8,9,13,17,21,20,22,18,16,19,23,27,31,28,29,25,24,26,30,34,38,36]⟩
private theorem h24 : test false 5 2 r24 = true := by decide
private def r25 : Row := ⟨7,3,[11,8,9,13,17,16,18,22,20,21,25,24,26,30,28,29,33,32,34,38,36,37,41,45,44,46,42,40,43,47,51,2,0,1,49,48,50,3,7,4,6,10,14,12,15,19,23,27,31,35,39]⟩
private theorem h25 : test false 5 2 r25 = true := by decide
private def r26 : Row := ⟨7,5,[11,8,10,14,18,16,17,21,20,22,26,24,25,29,28,30,34,32,33,37,36,38,42,46,44,47,43,40,41,45,49,53,52,54,50,48,51,55,59,2,0,1,57,56,58,3,7,4,5,9,13,12,15,19,23,27,31,35,39]⟩
private theorem h26 : test false 5 2 r26 = true := by decide
private def r27 : Row := ⟨7,7,[11,8,9,13,17,16,18,22,20,21,25,24,26,30,28,29,33,32,34,38,36,37,41,45,44,47,43,40,42,46,50,54,52,55,51,48,49,53,57,61,60,62,58,56,59,63,67,2,0,1,65,64,66,3,7,4,6,10,14,12,15,19,23,27,31,35,39]⟩
private theorem h27 : test false 5 2 r27 = true := by decide
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27]
theorem keys : rows.map pairKey = expected false := by decide
theorem checked (r : Row) (h : r ∈ rows) : test false 5 2 r = true := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
end LongCyclePartite.FlowerCertificates.Split52
