import FlowerPQPaths

namespace LongCyclePartite.FlowerBase

theorem odd_two_regular_cut_sizes {m : Nat} (odd : m%2=1)
    (F : Nat→Nat) (closes : F m=F 0) (localRule : ∀ j<m, F j+F (j+1)=4) :
    ∀ j≤m, F j=2 := by
  have alternating : ∀ j≤m, (if j%2=0 then F j=F 0 else F j=F 1) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro jm
      have v := localRule j (by omega)
      have root : F 0+F 1=4 := localRule 0 (by omega)
      have prev := ih (by omega)
      by_cases eo : j%2=0
      · have so : (j+1)%2≠0 := by omega
        simp [eo] at prev
        simp [so]
        omega
      · have so : (j+1)%2=0 := by omega
        simp [eo] at prev
        simp [so]
        omega
  have eq : F 0=F 1 := by
    have e := alternating m (Nat.le_refl _)
    have z : m%2≠0 := by omega
    simpa [z,closes] using e
  have rt : F 0+F 1=4 := localRule 0 (by omega)
  intro j jlt
  have a := alternating j jlt
  by_cases z : j%2=0 <;> simp [z] at a <;> omega

abbrev Lane := Fin 3

def crossSwap (a b x : Lane) : Lane := if x=a then b else if x=b then a else x

theorem crossSwap_invol (a b x : Lane) : crossSwap a b (crossSwap a b x)=x := by
  by_cases h : a=b
  · subst b; by_cases q : x=a <;> simp [crossSwap,q]
  · by_cases c : x=a
    · subst x; simp [crossSwap,h,Ne.symm h]
    · by_cases d : x=b
      · subst x; simp [crossSwap,h,Ne.symm h]
      · simp [crossSwap,c,d]

def parity3 (a b c : Lane) : Bool :=
  ((a.val<b.val) && (b.val<c.val)) || ((b.val<c.val) && (c.val<a.val)) ||
    ((c.val<a.val) && (a.val<b.val))

private theorem cases_lane (a : Lane) : a=0 ∨ a=1 ∨ a=2 := by
  have h := a.isLt
  have al : a.val=0 ∨ a.val=1 ∨ a.val=2 := by omega
  rcases al with a|a|a
  · exact Or.inl (Fin.ext a)
  · exact Or.inr (Or.inl (Fin.ext a))
  · exact Or.inr (Or.inr (Fin.ext a))

theorem parity3_switched (a b c u v : Lane) (ab : a≠b) (ac : a≠c) (bc : b≠c) (uv : u≠v) :
    parity3 (crossSwap u v a) (crossSwap u v b) (crossSwap u v c)= !(parity3 a b c) := by
  rcases cases_lane a with rfl|rfl|rfl <;> rcases cases_lane b with rfl|rfl|rfl <;>
    rcases cases_lane c with rfl|rfl|rfl <;> first | contradiction |
      (rcases cases_lane u with rfl|rfl|rfl <;> rcases cases_lane v with rfl|rfl|rfl <;>
        first | contradiction | decide)

theorem parity3_close_fixed_missing (a b c a' b' : Lane) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ab' : a'≠b') (ac' : a'≠c) (bc' : b'≠c) (par : parity3 a b c=parity3 a' b' c) :
    a=a' ∧ b=b' := by
  rcases cases_lane a with rfl|rfl|rfl <;> rcases cases_lane b with rfl|rfl|rfl <;>
    rcases cases_lane c with rfl|rfl|rfl <;> first | contradiction |
      (rcases cases_lane a' with rfl|rfl|rfl <;> rcases cases_lane b' with rfl|rfl|rfl <;>
        first | contradiction | decide | (have e := Bool.noConfusion par; contradiction))

#print axioms odd_two_regular_cut_sizes
#print axioms parity3_switched
#print axioms parity3_close_fixed_missing
end LongCyclePartite.FlowerBase
