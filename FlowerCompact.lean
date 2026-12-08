import FlowerWitnessGrow

namespace LongCyclePartite.FlowerBase

def compressed (q : Nat) : Nat := if q<4 then q else 4+q%4

theorem compressed_short {q : Nat} (h : q≤7) : compressed q=q := by
  unfold compressed
  split <;> omega
theorem compressed_le (q : Nat) : compressed q≤7 := by
  unfold compressed
  split <;> omega
theorem compressed_nonzero {q : Nat} : compressed q=0 ↔ q=0 := by
  unfold compressed
  split <;> omega
theorem compressed_step {q : Nat} (h : 8≤q) : compressed (q-4)=compressed q := by
  have a : ¬q-4<4 := by omega
  have b : ¬q<4 := by omega
  simp [compressed,a,b]
  omega

def shapeSize (same : Bool) (g c : Nat) : Nat := (if same then 2 else 3)+g+c
def shapeCol (same : Bool) (g : Nat) : Nat := if same then 1 else 2+g

def goodShape (same : Bool) (g c : Nat) : Prop :=
  1≤c ∧ 5≤shapeSize same g c ∧ shapeSize same g c%2=1 ∧ (same=true → g=0)

theorem shape_first_lt {same g c} (ok : goodShape same g c) : 1+1<shapeSize same g c := by
  have := ok.2.1
  omega

theorem shape_second_lt {same g c} (ok : goodShape same g c) :
    shapeCol same g+1<shapeSize same g c := by
  have hc := ok.1
  have h := ok.2.2.2
  cases same <;> simp [shapeCol,shapeSize] <;> omega

def shapeWitness (same : Bool) (g c : Nat) (ok : goodShape same g c) (A B : LocalMark)
    (miss : Nat) : Prop :=
  localWitness (shape_first_lt ok) (shape_second_lt ok) A B miss

theorem transport_local {m n j k q : Nat} (mn : m=n) (kq : k=q)
    {hj : j+1<m} {hk : k+1<m} {hj' : j+1<n} {hk' : q+1<n}
    {A B : LocalMark} {s : Nat} (w : localWitness hj hk A B s) : localWitness hj' hk' A B s := by
  cases mn
  cases kq
  exact w

theorem compact_reduction (A B : LocalMark) (same : Bool) (miss : Nat→Nat) (mm : ∀ g,miss g≤1)
    (small : ∀ g c (ok : goodShape same g c), g≤7 → c≤7 → shapeWitness same g c ok A B (miss g)) :
    ∀ g c (ok : goodShape same g c), shapeWitness same g c ok A B (miss (compressed g)) := by
  intro g c
  have hh : ∀ n : Nat, ∀ g c, g+c=n → ∀ ok : goodShape same g c,
      shapeWitness same g c ok A B (miss (compressed g)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro g c sum ok
      have kept := ok
      obtain ⟨cl,sz,odd,sameG⟩ := kept
      by_cases shG : g≤7
      · by_cases shC : c≤7
        · rw [compressed_short shG]
          exact small g c ok shG shC
        · have c4 : 4≤c := by omega
          have size : shapeSize same g (c-4)+4=shapeSize same g c := by unfold shapeSize; omega
          have big : 5≤shapeSize same g (c-4) := by
            unfold shapeSize
            cases same <;> simp <;> omega
          have ok' : goodShape same g (c-4) := ⟨by omega,big,by omega,sameG⟩
          have prev := ih (g+(c-4)) (by omega) g (c-4) rfl ok'
          have blank : shapeCol same g+5≤shapeSize same g (c-4) := by
            cases same <;> simp [shapeCol,shapeSize] <;> omega
          have jle : 1≤shapeCol same g := by cases same <;> simp [shapeCol] <;> omega
          have new := witness_grow_tail big (shape_first_lt ok') (shape_second_lt ok') jle blank
            (mm (compressed g)) A B prev
          exact transport_local size rfl new
      · have d : 8≤g := by omega
        have no : same=false := by
          cases same
          · rfl
          · have := sameG rfl
            omega
        subst same
        have g4 : 4≤g := by omega
        have size : shapeSize false (g-4) c+4=shapeSize false g c := by
          simp [shapeSize]
          omega
        have big : 5≤shapeSize false (g-4) c := by simp [shapeSize]; omega
        have ok' : goodShape false (g-4) c := ⟨cl,big,by omega,by simp⟩
        have prev := ih (g-4+c) (by omega) (g-4) c rfl ok'
        rw [compressed_step d] at prev
        have blank : 1+5≤shapeCol false (g-4) := by simp [shapeCol]; omega
        have new := witness_grow_between big (shape_first_lt ok') (shape_second_lt ok') blank
          (mm (compressed g)) A B prev
        have cols : shapeCol false (g-4)+4=shapeCol false g := by simp [shapeCol]; omega
        exact transport_local size cols new
  exact hh (g+c) g c rfl

#print axioms compact_reduction
end LongCyclePartite.FlowerBase
