import FlowerPumpGadgets

namespace LongCyclePartite.FlowerPump

def stripFourAdjB (u v : Fin 16) : Bool :=
  if u.val/4=v.val/4 then (u.val%4==0 && v.val%4!=0) || (v.val%4==0 && u.val%4!=0)
  else (u.val/4+1==v.val/4 || v.val/4+1==u.val/4) && u.val%4==v.val%4 && u.val%4!=0

def stripFourAdj (u v : Fin 16) : Prop := stripFourAdjB u v=true

def tipAt (j : Fin 4) (i : Fin 3) : Fin 16 :=
  ⟨4*j.val+i.val+1,by have := j.isLt; have := i.isLt; omega⟩

def oneFour (a b c : Fin 3) : List (Fin 16) :=
  [tipAt 0 a,tipAt 1 a,4,tipAt 1 c,tipAt 0 c,0,tipAt 0 b,tipAt 1 b,
   tipAt 2 b,tipAt 3 b,12,tipAt 3 c,tipAt 2 c,8,tipAt 2 a,tipAt 3 a]

def twoFourMain (a c : Fin 3) : List (Fin 16) :=
  [tipAt 0 a,0,tipAt 0 c,tipAt 1 c,4,tipAt 1 a,
   tipAt 2 a,8,tipAt 2 c,tipAt 3 c,12,tipAt 3 a]

def twoFourPlain (b : Fin 3) : List (Fin 16) :=
  [tipAt 0 b,tipAt 1 b,tipAt 2 b,tipAt 3 b]

private theorem three' (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by
  have n := x.isLt
  have h : x.val=0 ∨ x.val=1 ∨ x.val=2 := by omega
  exact h.elim (fun h => Or.inl (Fin.ext h))
    (fun h => h.elim (fun h => Or.inr (Or.inl (Fin.ext h))) (fun h => Or.inr (Or.inr (Fin.ext h))))

theorem one_four_route (a b c : Fin 3) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    let p := oneFour a b c
    p.Nodup ∧ chain stripFourAdj p ∧ p.head?=some (tipAt 0 a) ∧
      p.getLast?=some (tipAt 3 a) ∧ p.length=16 := by
  have h : (oneFour a b c).Nodup ∧ FinCycleCheck.chainOK stripFourAdjB (oneFour a b c)=true := by
    rcases three' a with rfl|rfl|rfl <;> rcases three' b with rfl|rfl|rfl <;>
      rcases three' c with rfl|rfl|rfl <;> first | contradiction | decide
  exact ⟨h.1,FinCycleCheck.chain_checked _ _ h.2,rfl,rfl,rfl⟩

theorem two_four_routes (a b c : Fin 3) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    let p := twoFourMain a c
    let q := twoFourPlain b
    (p++q).Nodup ∧ chain stripFourAdj p ∧ chain stripFourAdj q ∧
      p.head?=some (tipAt 0 a) ∧ p.getLast?=some (tipAt 3 a) ∧
      q.head?=some (tipAt 0 b) ∧ q.getLast?=some (tipAt 3 b) ∧ (p++q).length=16 := by
  have h : (twoFourMain a c++twoFourPlain b).Nodup ∧
    FinCycleCheck.chainOK stripFourAdjB (twoFourMain a c)=true ∧
    FinCycleCheck.chainOK stripFourAdjB (twoFourPlain b)=true := by
    rcases three' a with rfl|rfl|rfl <;> rcases three' b with rfl|rfl|rfl <;>
      rcases three' c with rfl|rfl|rfl <;> first | contradiction | decide
  exact ⟨h.1,FinCycleCheck.chain_checked _ _ h.2.1,FinCycleCheck.chain_checked _ _ h.2.2,rfl,rfl,rfl,rfl,rfl⟩

theorem tip_complement (a b : Fin 3) (ne : a≠b) : ∃ c : Fin 3, a≠c ∧ b≠c := by
  rcases three' a with rfl|rfl|rfl <;> rcases three' b with rfl|rfl|rfl <;>
  first | contradiction | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ |
    exact ⟨2,by decide,by decide⟩

#print axioms one_four_route
#print axioms two_four_routes
end LongCyclePartite.FlowerPump