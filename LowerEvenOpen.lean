import LowerEvenNoDouble

namespace LongCyclePartite
namespace LowerPath

section AlternatingOpen
variable {V : Type} {R : V → V → Prop}

def Alternates (R : V → V → Prop) (h : V → Bool) (x y : V) : Prop :=
  R x y ∧ h x≠h y

def ViaLow (R : V → V → Prop) (h : V → Bool) (endLow : V) (x y : V) : Prop :=
  ∃ z, h z=false ∧ z≠endLow ∧ R x z ∧ R z y

theorem alternating_open_projection (flag : V → Bool)
    (p : List V) (nd : p.Nodup) {x y : V}
    (c : chain (Alternates R flag) p) (h : p.head?=some x) (t : p.getLast?=some y)
    (hx : flag x=true) (hy : flag y=false) :
    ∃ b, (p.filter flag).head?=some x ∧ (p.filter flag).getLast?=some b ∧
      chain (ViaLow R flag y) (p.filter flag) ∧ R b y ∧ p.length=2*(p.filter flag).length := by
  cases p with
  | nil => cases h
  | cons a r =>
    have ae : a=x := Option.some.inj h
    subst a
    cases r with
    | nil =>
      have e : x=y := Option.some.inj t
      exact False.elim (Bool.noConfusion (hx.symm.trans (e.symm ▸ hy)))
    | cons b r =>
      have blo : flag b=false := by
        cases tf : flag b
        · rfl
        · exact False.elim (c.1.2 (hx.trans tf.symm))
      cases r with
      | nil =>
        have e : b=y := Option.some.inj t
        subst b
        have h : ([x,y].filter flag)=[x] := by simp [hx,hy]
        rw [h]
        exact ⟨x,rfl,rfl,trivial,c.1.1,rfl⟩
      | cons a r =>
        have ahi : flag a=true := by
          cases tf : flag a
          · exact False.elim (c.2.1.2 (blo.trans tf.symm))
          · rfl
        have tail := (List.nodup_cons.mp (List.nodup_cons.mp nd).2)
        have last : (a::r).getLast?=some y := by simpa using t
        obtain ⟨v,f,l,cc,vy,ln⟩ :=
          alternating_open_projection flag (a::r) tail.2 c.2.2 rfl last ahi hy
        have bn : b≠y := fun e => tail.1 (e.symm ▸ getLast_mem last)
        have hop : ViaLow R flag y x a := ⟨b,blo,bn,c.1.1,c.2.1.1⟩
        have h : (x::b::a::r).filter flag=x::((a::r).filter flag) := by
          simp [hx,blo,List.filter_cons]
        rw [h]
        refine ⟨v,rfl,?_,chain_prepend cc f hop,vy,?_⟩
        · rw [List.getLast?_cons,l]; rfl
        · simp only [List.length_cons] at ln ⊢
          omega
termination_by p.length

theorem alternating_odd_count (flag : V → Bool) (p : List V)
    {x y : V} (c : chain (Alternates R flag) p)
    (h : p.head?=some x) (t : p.getLast?=some y)
    (hx : flag x=flag y) :
    p.length+2*highBit flag x=2*(p.filter flag).length+1 := by
  cases p with
  | nil => cases h
  | cons a r =>
    have e : a=x := Option.some.inj h
    subst a
    cases r with
    | nil =>
      cases f : flag x <;> simp [f,highBit]
    | cons b r =>
      cases r with
      | nil =>
        have e : b=y := Option.some.inj t
        exact False.elim (c.1.2 (hx.trans (congrArg flag e).symm))
      | cons a r =>
        have eq : flag x=flag a := by
          have l := c.1.2
          have m := c.2.1.2
          cases fx : flag x <;> cases fb : flag b <;> cases fa : flag a <;> simp_all
        have lr : (a::r).getLast?=some y := by simpa using t
        have h₀ := alternating_odd_count flag (a::r) c.2.2 rfl lr (eq.symm.trans hx)
        have one : highBit flag x+highBit flag b=1 := by
          have l := c.1.2
          cases fx : flag x <;> cases fb : flag b <;> simp_all [highBit]
        simp only [high_cons_length,List.length_cons] at h₀ ⊢
        have eb := congrArg (fun x => if x then (1:Nat) else 0) eq
        change highBit flag x=highBit flag a at eb
        omega
termination_by p.length

theorem alternating_even_count (flag : V → Bool) (p : List V)
    {x y : V} (c : chain (Alternates R flag) p)
    (h : p.head?=some x) (t : p.getLast?=some y)
    (hx : flag x≠flag y) : p.length=2*(p.filter flag).length := by
  cases p with
  | nil => cases h
  | cons a r =>
    have e : a=x := Option.some.inj h
    subst a
    cases r with
    | nil => exact False.elim (hx (congrArg flag (Option.some.inj t)))
    | cons b r =>
      have eq : flag b=flag y := by
        have l := c.1.2
        cases fx : flag x <;> cases fb : flag b <;> cases fy : flag y <;> simp_all
      have t' : (b::r).getLast?=some y := by simpa using t
      have odd := alternating_odd_count flag (b::r) c.2 rfl t' eq
      have one : highBit flag x+highBit flag b=1 := by
        have l := c.1.2
        cases fx : flag x <;> cases fb : flag b <;> simp_all [highBit]
      simp only [high_cons_length,List.length_cons] at odd ⊢
      omega

end AlternatingOpen

#print axioms alternating_open_projection
#print axioms alternating_odd_count
#print axioms alternating_even_count
end LowerPath
end LongCyclePartite