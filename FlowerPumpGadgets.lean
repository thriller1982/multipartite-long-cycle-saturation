import FinCycleCheck
namespace LongCyclePartite
namespace FlowerPump

def stripAdjB (u v : Fin 8) : Bool :=
  if u.val/4 = v.val/4 then (u.val%4==0 && v.val%4!=0) || (v.val%4==0 && u.val%4!=0)
  else u.val%4==v.val%4 && u.val%4!=0

def stripAdj (u v : Fin 8) : Prop := stripAdjB u v = true

def leftTip (i : Fin 3) : Fin 8 := ⟨i.val+1, by have := i.isLt; omega⟩
def rightTip (i : Fin 3) : Fin 8 := ⟨i.val+5, by have := i.isLt; omega⟩

def oneWire (a b c : Fin 3) : List (Fin 8) :=
  [leftTip a, rightTip a, 4, rightTip c, leftTip c, 0, leftTip b, rightTip b]

def twoWireLong (a c : Fin 3) : List (Fin 8) :=
  [leftTip a, 0, leftTip c, rightTip c, 4, rightTip a]

def twoWireShort (b : Fin 3) : List (Fin 8) := [leftTip b,rightTip b]

private theorem three (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have b := x.isLt
  have h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  exact h.elim (fun h => Or.inl (Fin.ext h))
    (fun h => h.elim (fun h => Or.inr (Or.inl (Fin.ext h))) (fun h => Or.inr (Or.inr (Fin.ext h))))

theorem one_wire_route (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let p := oneWire a b c
    p.Nodup ∧ chain stripAdj p ∧ p.head? = some (leftTip a) ∧
      p.getLast? = some (rightTip b) ∧ p.length = 8 := by
  have h : (oneWire a b c).Nodup ∧ FinCycleCheck.chainOK stripAdjB (oneWire a b c) = true := by
    rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
      rcases three c with rfl|rfl|rfl <;> first | contradiction | decide
  exact ⟨h.1,FinCycleCheck.chain_checked _ _ h.2,rfl,rfl,rfl⟩

theorem two_wire_routes (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let p := twoWireLong a c
    let q := twoWireShort b
    (p++q).Nodup ∧ chain stripAdj p ∧ chain stripAdj q ∧
      p.head? = some (leftTip a) ∧ p.getLast? = some (rightTip a) ∧
      q.head? = some (leftTip b) ∧ q.getLast? = some (rightTip b) ∧ (p++q).length = 8 := by
  have h : (twoWireLong a c ++ twoWireShort b).Nodup ∧
      FinCycleCheck.chainOK stripAdjB (twoWireLong a c) = true ∧
      FinCycleCheck.chainOK stripAdjB (twoWireShort b) = true := by
    rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
      rcases three c with rfl|rfl|rfl <;> first | contradiction | decide
  exact ⟨h.1,FinCycleCheck.chain_checked _ _ h.2.1,FinCycleCheck.chain_checked _ _ h.2.2,
    rfl,rfl,rfl,rfl,rfl⟩

theorem clean_cut {l0 l1 l2 r0 r1 r2 s0 s1 s2 : Nat}
    (l : l0+l1+l2 ≤ 3) (r : r0+r1+r2 ≤ 3)
    (center : s0+s1+s2 = 2)
    (tip0 : l0+r0+s0 = 2) (tip1 : l1+r1+s1 = 2) (tip2 : l2+r2+s2 = 2) :
    l0+l1+l2 = 1 ∨ l0+l1+l2 = 2 ∨ r0+r1+r2 = 1 ∨ r0+r1+r2 = 2 := by omega

#print axioms one_wire_route
#print axioms two_wire_routes
#print axioms clean_cut
end FlowerPump
end LongCyclePartite