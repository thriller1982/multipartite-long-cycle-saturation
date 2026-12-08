import AlternatingCycles

namespace LongCyclePartite
namespace OddHost

def aVertex {h k n : Nat} (hk : 3 ≤ k) (hn : h ≤ n) (i : Fin h) :
    Vertex k n := (⟨0, by omega⟩, ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩)

private theorem predBound {i h n : Nat} (hi : i < h+1) (pos : 0 < i)
    (hn : h ≤ n) : i-1 < n := by omega

def bVertex {h k n : Nat} (hk : 3 ≤ k) (hn : h ≤ n) (hp : 0 < h)
    (i : Fin (h+1)) : Vertex k n :=
  if hi : i.val = 0 then (⟨1,by omega⟩, ⟨0,Nat.lt_of_lt_of_le hp hn⟩)
  else (⟨2,by omega⟩, ⟨i.val-1,predBound i.isLt (Nat.pos_of_ne_zero hi) hn⟩)

def supportIndex (i : Nat) : Nat := if i = 2 then 0 else if i < 2 then i+1 else i

theorem supportIndex_bound {i k h : Nat} (iLt : i < k) (hl : k ≤ h+1)
    (hk : 3 ≤ k) : supportIndex i < h+1 := by
  by_cases h2 : i = 2 <;> by_cases lt : i < 2 <;> simp [supportIndex,h2,lt] <;> omega

def support {h k : Nat} (hk : 3 ≤ k) (hl : k ≤ h+1) (i : Fin k) : Fin (h+1) :=
  ⟨supportIndex i.val, supportIndex_bound i.isLt hl hk⟩

theorem a_inj {h k n : Nat} (hk : 3 ≤ k) (hn : h ≤ n) {i j : Fin h}
    (eq : aVertex hk hn i = aVertex hk hn j) : i = j :=
  Fin.ext (congrArg (fun x : Vertex k n => x.2.val) eq)

theorem b_inj {h k n : Nat} (hk : 3 ≤ k) (hn : h ≤ n) (hp : 0 < h)
    {i j : Fin (h+1)} (eq : bVertex hk hn hp i = bVertex hk hn hp j) : i = j := by
  apply Fin.ext
  have e1 := congrArg (fun x : Vertex k n => x.1.val) eq
  have e2 := congrArg (fun x : Vertex k n => x.2.val) eq
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
    simp [bVertex,hi,hj] at e1 e2 <;> omega

theorem ab_disjoint {h k n : Nat} (hk : 3 ≤ k) (hn : h ≤ n) (hp : 0 < h)
    (i : Fin h) (j : Fin (h+1)) : (aVertex hk hn i).1 ≠ (bVertex hk hn hp j).1 := by
  intro eq
  have e := congrArg Fin.val eq
  by_cases hj : j.val = 0 <;> simp [aVertex,bVertex,hj] at e

theorem supportIndex_inj {i j : Nat} (eq : supportIndex i = supportIndex j) : i = j := by
  by_cases i2 : i = 2 <;> by_cases j2 : j = 2 <;>
    by_cases il : i < 2 <;> by_cases jl : j < 2 <;>
    simp [supportIndex,i2,j2,il,jl] at eq <;> omega

theorem support_inj {h k : Nat} (hk : 3 ≤ k) (hl : k ≤ h+1) {i j : Fin k}
    (eq : support hk hl i = support hk hl j) : i = j :=
  Fin.ext (supportIndex_inj (congrArg Fin.val eq))

theorem support_other_part {h k n : Nat} (hk : 3 ≤ k) (hl : k ≤ h+1)
    (hn : h ≤ n) (hp : 0 < h) (i : Fin k) :
    (bVertex hk hn hp (support hk hl i)).1 ≠ i := by
  intro eq
  have e := congrArg Fin.val eq
  by_cases h2 : i.val = 2 <;> by_cases il : i.val < 2 <;> by_cases hz : i.val = 0 <;>
    simp [bVertex, support, supportIndex, h2, il, hz] at e <;> omega

#print axioms support_inj
#print axioms support_other_part
end OddHost
end LongCyclePartite
