import LowerEvenOuterGate

namespace LongCyclePartite
namespace LowerPath

theorem tight_double_slot_roles {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (Q : Skeleton G A vs es) (exactE : ExactEdges G es) (all : ∀ x, x∈vs)
    (assign : CoreV k n×CoreV k n → CoreV k n)
    (assigns : ∀ e∈doubleEdges G A es,
       assign e=(Q.get (.double e)).a ∨ assign e=(Q.get (.double e)).b)
    (slots : ∀ x∈highListOf G A vs, let p := degreeAt Q.extraEdges x
      let d := countCharges (doubleEdges G A es) assign x
      (3≤degreeAt Q.simpleEdges x ∧ p=0 ∧ d=0) ∨
      (degreeAt Q.simpleEdges x=2 ∧ p=1 ∧ d=0) ∨
      (degreeAt Q.simpleEdges x=2 ∧ p=2 ∧ d=2))
    {e : CoreV k n×CoreV k n} (em : e∈doubleEdges G A es) :
    let j := Q.get (.double e)
    (assign e=j.a ∧ degreeAt Q.simpleEdges j.a=2 ∧ degreeAt Q.extraEdges j.a=2 ∧
        degreeAt Q.simpleEdges j.b=2 ∧ degreeAt Q.extraEdges j.b=1) ∨
    (assign e=j.b ∧ degreeAt Q.simpleEdges j.b=2 ∧ degreeAt Q.extraEdges j.b=2 ∧
        degreeAt Q.simpleEdges j.a=2 ∧ degreeAt Q.extraEdges j.a=1) := by
  classical
  let j := Q.get (.double e)
  have ex : ThreadKey.double e∈Q.extra := Q.doubleIn e.1 e.2 em
  have good := Q.sound _ (Q.extraSub _ ex)
  have ne := localThread_distinct good
  have h := localThread_high good
  have nh := localThread_near (fun t => ⟨G.symmetric t.1,t.2.2,t.2.1⟩) good
  have aX : j.a∈highListOf G A vs := mem_high_list.mpr ⟨all _,nh.1.2.1,h.1⟩
  have bX : j.b∈highListOf G A vs := mem_high_list.mpr ⟨all _,nh.2.2.1,h.2⟩
  have ap := Q.touches_gives_positive ex (Or.inl (show j.a=j.a from rfl))
  have bp := Q.touches_gives_positive ex (Or.inr (show j.b=j.b from rfl))
  have credited : 1≤countCharges (doubleEdges G A es) assign (assign e) := by
    rw [countCharges_filter]
    have m : e∈(doubleEdges G A es).filter (fun t => assign e==assign t) :=
      List.mem_filter.mpr ⟨em,by simp⟩
    generalize hg : (doubleEdges G A es).filter (fun t => assign e==assign t) = L at m ⊢
    cases L with
    | nil => cases m
    | cons a t => simp
  have caseSlot {x : CoreV k n} (xm : x∈highListOf G A vs)
      (pos : 1≤degreeAt Q.extraEdges x) :
      (degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=1 ∧
        countCharges (doubleEdges G A es) assign x=0) ∨
      (degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=2 ∧
        countCharges (doubleEdges G A es) assign x=2) := by
    rcases slots x xm with ⟨h,z,_⟩|h|h
    · omega
    · exact Or.inl h
    · exact Or.inr h
  have only {x : CoreV k n} (p : x=j.a ∨ x=j.b)
      (eq : countCharges (doubleEdges G A es) assign x=degreeAt Q.extraEdges x) :
      assign e=x := by
    obtain ⟨a,_,same,y⟩ := Q.tight_vertex_charges_every_extra exactE assign assigns eq ex p
    have z := ThreadKey.double.inj same
    simpa [z] using y
  rcases assigns e em with a|b
  · have zz : 1≤countCharges (doubleEdges G A es) assign j.a := a ▸ credited
    obtain ⟨a2,ap2,_⟩ := (caseSlot aX ap).resolve_left (fun f => by omega)
    rcases caseSlot bX bp with ⟨b2,bp1,_⟩|⟨b2,bp2,bc⟩
    · exact Or.inl ⟨a,a2,ap2,b2,bp1⟩
    · exact False.elim (ne (a.symm.trans (only (Or.inr rfl) (bc.trans bp2.symm))))
  · have zz : 1≤countCharges (doubleEdges G A es) assign j.b := b ▸ credited
    obtain ⟨b2,bp2,_⟩ := (caseSlot bX bp).resolve_left (fun f => by omega)
    rcases caseSlot aX ap with ⟨a2,ap1,_⟩|⟨a2,ap2,ac⟩
    · exact Or.inr ⟨b,b2,bp2,a2,ap1⟩
    · exact False.elim (ne ((only (Or.inl rfl) (ac.trans ap2.symm)).symm.trans b))

#print axioms tight_double_slot_roles
end LowerPath
end LongCyclePartite