import FlowerQ0_0_0
import FlowerQ0_0_1
import FlowerQ0_0_2
import FlowerQ0_0_3
import FlowerQ0_0_4
import FlowerQ0_0_5
import FlowerQ0_1_0
import FlowerQ0_1_1
import FlowerQ0_1_2
import FlowerQ0_1_3
import FlowerQ0_1_4
import FlowerQ0_1_5
import FlowerQ0_2_0
import FlowerQ0_2_1
import FlowerQ0_2_2
import FlowerQ0_2_3
import FlowerQ0_2_4
import FlowerQ0_2_5
import FlowerQ0_3_0
import FlowerQ0_3_1
import FlowerQ0_3_2
import FlowerQ0_3_3
import FlowerQ0_3_4
import FlowerQ0_3_5
import FlowerQ1_0_0
import FlowerQ1_0_1
import FlowerQ1_0_2
import FlowerQ1_0_3
import FlowerQ1_0_4
import FlowerQ1_0_5
import FlowerQ1_1_0
import FlowerQ1_1_1
import FlowerQ1_1_2
import FlowerQ1_1_3
import FlowerQ1_1_4
import FlowerQ1_1_5
import FlowerQ1_2_0
import FlowerQ1_2_1
import FlowerQ1_2_2
import FlowerQ1_2_3
import FlowerQ1_2_4
import FlowerQ1_2_5
import FlowerQ1_3_0
import FlowerQ1_3_1
import FlowerQ1_3_2
import FlowerQ1_3_3
import FlowerQ1_3_4
import FlowerQ1_3_5
import FlowerQ2_0_0
import FlowerQ2_0_1
import FlowerQ2_0_2
import FlowerQ2_0_3
import FlowerQ2_0_4
import FlowerQ2_0_5
import FlowerQ2_1_0
import FlowerQ2_1_1
import FlowerQ2_1_2
import FlowerQ2_1_3
import FlowerQ2_1_4
import FlowerQ2_1_5
import FlowerQ2_2_0
import FlowerQ2_2_1
import FlowerQ2_2_2
import FlowerQ2_2_3
import FlowerQ2_2_4
import FlowerQ2_2_5
import FlowerQ2_3_0
import FlowerQ2_3_1
import FlowerQ2_3_2
import FlowerQ2_3_3
import FlowerQ2_3_4
import FlowerQ2_3_5

namespace LongCyclePartite.FlowerCertificates
private theorem cases3 (a : Fin 3) : a=0 ∨ a=1 ∨ a=2 := by
  have x := a.isLt
  have d : a.val=0 ∨ a.val=1 ∨ a.val=2 := by omega
  rcases d with e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Fin.ext e))
private theorem cases4 (a : Fin 4) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by
  have x := a.isLt
  have d : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 := by omega
  rcases d with e|e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext e)))
private theorem cases6 (a : Fin 6) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by
  have x := a.isLt
  have d : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 ∨ a.val=5 := by omega
  rcases d with e|e|e|e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext e)))))
theorem q_finite_coverage (mode : Fin 3) (v : Fin 4) (e : Fin 6) :
    ∃ rows : List QRow, rows.map qPairKey=expectedQ mode.val ∧
      rows.all (testQ mode.val v.val e.val)=true := by
  rcases cases3 mode with rfl|rfl|rfl
  · rcases cases4 v with rfl|rfl|rfl|rfl
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q0_0_0,q0_0_0_coverage,q0_0_0_valid⟩
      · exact ⟨q0_0_1,q0_0_1_coverage,q0_0_1_valid⟩
      · exact ⟨q0_0_2,q0_0_2_coverage,q0_0_2_valid⟩
      · exact ⟨q0_0_3,q0_0_3_coverage,q0_0_3_valid⟩
      · exact ⟨q0_0_4,q0_0_4_coverage,q0_0_4_valid⟩
      · exact ⟨q0_0_5,q0_0_5_coverage,q0_0_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q0_1_0,q0_1_0_coverage,q0_1_0_valid⟩
      · exact ⟨q0_1_1,q0_1_1_coverage,q0_1_1_valid⟩
      · exact ⟨q0_1_2,q0_1_2_coverage,q0_1_2_valid⟩
      · exact ⟨q0_1_3,q0_1_3_coverage,q0_1_3_valid⟩
      · exact ⟨q0_1_4,q0_1_4_coverage,q0_1_4_valid⟩
      · exact ⟨q0_1_5,q0_1_5_coverage,q0_1_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q0_2_0,q0_2_0_coverage,q0_2_0_valid⟩
      · exact ⟨q0_2_1,q0_2_1_coverage,q0_2_1_valid⟩
      · exact ⟨q0_2_2,q0_2_2_coverage,q0_2_2_valid⟩
      · exact ⟨q0_2_3,q0_2_3_coverage,q0_2_3_valid⟩
      · exact ⟨q0_2_4,q0_2_4_coverage,q0_2_4_valid⟩
      · exact ⟨q0_2_5,q0_2_5_coverage,q0_2_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q0_3_0,q0_3_0_coverage,q0_3_0_valid⟩
      · exact ⟨q0_3_1,q0_3_1_coverage,q0_3_1_valid⟩
      · exact ⟨q0_3_2,q0_3_2_coverage,q0_3_2_valid⟩
      · exact ⟨q0_3_3,q0_3_3_coverage,q0_3_3_valid⟩
      · exact ⟨q0_3_4,q0_3_4_coverage,q0_3_4_valid⟩
      · exact ⟨q0_3_5,q0_3_5_coverage,q0_3_5_valid⟩
  · rcases cases4 v with rfl|rfl|rfl|rfl
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q1_0_0,q1_0_0_coverage,q1_0_0_valid⟩
      · exact ⟨q1_0_1,q1_0_1_coverage,q1_0_1_valid⟩
      · exact ⟨q1_0_2,q1_0_2_coverage,q1_0_2_valid⟩
      · exact ⟨q1_0_3,q1_0_3_coverage,q1_0_3_valid⟩
      · exact ⟨q1_0_4,q1_0_4_coverage,q1_0_4_valid⟩
      · exact ⟨q1_0_5,q1_0_5_coverage,q1_0_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q1_1_0,q1_1_0_coverage,q1_1_0_valid⟩
      · exact ⟨q1_1_1,q1_1_1_coverage,q1_1_1_valid⟩
      · exact ⟨q1_1_2,q1_1_2_coverage,q1_1_2_valid⟩
      · exact ⟨q1_1_3,q1_1_3_coverage,q1_1_3_valid⟩
      · exact ⟨q1_1_4,q1_1_4_coverage,q1_1_4_valid⟩
      · exact ⟨q1_1_5,q1_1_5_coverage,q1_1_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q1_2_0,q1_2_0_coverage,q1_2_0_valid⟩
      · exact ⟨q1_2_1,q1_2_1_coverage,q1_2_1_valid⟩
      · exact ⟨q1_2_2,q1_2_2_coverage,q1_2_2_valid⟩
      · exact ⟨q1_2_3,q1_2_3_coverage,q1_2_3_valid⟩
      · exact ⟨q1_2_4,q1_2_4_coverage,q1_2_4_valid⟩
      · exact ⟨q1_2_5,q1_2_5_coverage,q1_2_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q1_3_0,q1_3_0_coverage,q1_3_0_valid⟩
      · exact ⟨q1_3_1,q1_3_1_coverage,q1_3_1_valid⟩
      · exact ⟨q1_3_2,q1_3_2_coverage,q1_3_2_valid⟩
      · exact ⟨q1_3_3,q1_3_3_coverage,q1_3_3_valid⟩
      · exact ⟨q1_3_4,q1_3_4_coverage,q1_3_4_valid⟩
      · exact ⟨q1_3_5,q1_3_5_coverage,q1_3_5_valid⟩
  · rcases cases4 v with rfl|rfl|rfl|rfl
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q2_0_0,q2_0_0_coverage,q2_0_0_valid⟩
      · exact ⟨q2_0_1,q2_0_1_coverage,q2_0_1_valid⟩
      · exact ⟨q2_0_2,q2_0_2_coverage,q2_0_2_valid⟩
      · exact ⟨q2_0_3,q2_0_3_coverage,q2_0_3_valid⟩
      · exact ⟨q2_0_4,q2_0_4_coverage,q2_0_4_valid⟩
      · exact ⟨q2_0_5,q2_0_5_coverage,q2_0_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q2_1_0,q2_1_0_coverage,q2_1_0_valid⟩
      · exact ⟨q2_1_1,q2_1_1_coverage,q2_1_1_valid⟩
      · exact ⟨q2_1_2,q2_1_2_coverage,q2_1_2_valid⟩
      · exact ⟨q2_1_3,q2_1_3_coverage,q2_1_3_valid⟩
      · exact ⟨q2_1_4,q2_1_4_coverage,q2_1_4_valid⟩
      · exact ⟨q2_1_5,q2_1_5_coverage,q2_1_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q2_2_0,q2_2_0_coverage,q2_2_0_valid⟩
      · exact ⟨q2_2_1,q2_2_1_coverage,q2_2_1_valid⟩
      · exact ⟨q2_2_2,q2_2_2_coverage,q2_2_2_valid⟩
      · exact ⟨q2_2_3,q2_2_3_coverage,q2_2_3_valid⟩
      · exact ⟨q2_2_4,q2_2_4_coverage,q2_2_4_valid⟩
      · exact ⟨q2_2_5,q2_2_5_coverage,q2_2_5_valid⟩
    · rcases cases6 e with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨q2_3_0,q2_3_0_coverage,q2_3_0_valid⟩
      · exact ⟨q2_3_1,q2_3_1_coverage,q2_3_1_valid⟩
      · exact ⟨q2_3_2,q2_3_2_coverage,q2_3_2_valid⟩
      · exact ⟨q2_3_3,q2_3_3_coverage,q2_3_3_valid⟩
      · exact ⟨q2_3_4,q2_3_4_coverage,q2_3_4_valid⟩
      · exact ⟨q2_3_5,q2_3_5_coverage,q2_3_5_valid⟩

#print axioms q_finite_coverage
end LongCyclePartite.FlowerCertificates