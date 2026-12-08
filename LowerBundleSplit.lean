import LowerActualIncidence

namespace LongCyclePartite
namespace LowerPath

section Separate
variable {J K : Type} [DecidableEq K]

def splitLast (key : J → K) : List J → List J×List J
  | [] => ([],[])
  | a::t =>
    let p := splitLast key t
    if key a∈p.1.map key then (p.1,a::p.2) else (a::p.1,p.2)

theorem splitLast_membership (key : J → K) (l : List J) {j : J} :
    j∈l ↔ j∈(splitLast key l).1 ∨ j∈(splitLast key l).2 := by
  induction l with
  | nil => simp [splitLast]
  | cons a t ih =>
    by_cases h : key a∈(splitLast key t).1.map key <;> simp [splitLast,h,ih,or_assoc,or_left_comm]

theorem splitLast_key_membership (key : J → K) (l : List J) {k : K} :
    k∈(splitLast key l).1.map key ↔ k∈l.map key := by
  induction l with
  | nil => simp [splitLast]
  | cons a t ih =>
    by_cases h : key a∈(splitLast key t).1.map key
    · simp [splitLast,h,←ih]
      exact fun he => he.symm ▸ List.mem_map.mp h
    · simp [splitLast,h,ih]

theorem splitLast_keys_nodup (key : J → K) (l : List J) :
    ((splitLast key l).1.map key).Nodup := by
  induction l with
  | nil => simp [splitLast]
  | cons a t ih =>
    by_cases h : key a∈(splitLast key t).1.map key <;> simp [splitLast,h,ih]

theorem splitLast_sum (key : J → K) (f : J → Nat) (l : List J) :
    (l.map f).sum = ((splitLast key l).1.map f).sum+((splitLast key l).2.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : key a∈(splitLast key t).1.map key <;> simp [splitLast,h,ih] <;> omega

theorem splitLast_length (key : J → K) (l : List J) :
    l.length=(splitLast key l).1.length+(splitLast key l).2.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : key a∈(splitLast key t).1.map key <;> simp [splitLast,h,ih] <;> omega

theorem splitLast_early_extra (key : J → K) {left right : List J} {j : J}
    (h : key j∈right.map key) : j∈(splitLast key (left++j::right)).2 := by
  induction left with
  | nil =>
    have w := (splitLast_key_membership key right).mpr h
    simp [splitLast,w]
  | cons a t ih =>
    change j∈(splitLast key (a::(t++j::right))).2
    by_cases ex : key a∈(splitLast key (t++j::right)).1.map key <;> simp [splitLast,ex,ih]

end Separate

def pairKey {k n : Nat} (x y : Vertex k n) : Vertex k n×Vertex k n :=
  if x.1.val<y.1.val ∨ (x.1.val=y.1.val ∧ x.2.val<y.2.val) then (x,y) else (y,x)

theorem key_swaps {k n : Nat} (x y : Vertex k n) : pairKey x y=pairKey y x := by
  by_cases e : x=y
  · subst y
    rfl
  · have a : x.1.val≠y.1.val ∨ x.2.val≠y.2.val := by
      apply Classical.byContradiction
      intro h
      have l : x.1.val=y.1.val := Classical.byContradiction (fun f => h (Or.inl f))
      have r : x.2.val=y.2.val := Classical.byContradiction (fun f => h (Or.inr f))
      exact e (Prod.ext (Fin.ext l) (Fin.ext r))
    unfold pairKey
    split <;> split
    · rename_i h g
      rcases h with h|⟨h,j⟩ <;> rcases g with g|⟨g,i⟩ <;> omega
    · rfl
    · rfl
    · rename_i h g
      rcases a with a|a
      · omega
      · by_cases b : x.1.val=y.1.val <;> omega

theorem key_unordered {k n : Nat} (a b : Vertex k n) :
    EdgeEq a b (pairKey a b) := by
  unfold pairKey
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem key_injective_unordered {k n : Nat} {a b x y : Vertex k n}
    (h : pairKey a b=pairKey x y) : (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have p := key_unordered a b
  have q : EdgeEq x y (pairKey a b) := h.symm ▸ key_unordered x y
  rcases p with ⟨a₁,b₁⟩|⟨a₁,b₁⟩ <;> rcases q with ⟨x₁,y₁⟩|⟨x₁,y₁⟩
  · exact Or.inl ⟨a₁.trans x₁.symm,b₁.trans y₁.symm⟩
  · exact Or.inr ⟨a₁.trans y₁.symm,b₁.trans x₁.symm⟩
  · exact Or.inr ⟨a₁.trans y₁.symm,b₁.trans x₁.symm⟩
  · exact Or.inl ⟨a₁.trans x₁.symm,b₁.trans y₁.symm⟩

theorem key_degree_invariant {k n : Nat} (x a b : Vertex k n) :
    hit x (pairKey a b).1+hit x (pairKey a b).2 = hit x a+hit x b := by
  unfold pairKey
  split <;> simp [Nat.add_comm]

#print axioms splitLast_early_extra
#print axioms key_injective_unordered
end LowerPath
end LongCyclePartite