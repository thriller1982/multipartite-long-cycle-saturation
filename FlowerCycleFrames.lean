import FlowerCycleFlux

namespace LongCyclePartite.FlowerBase.CycleCut

structure Frame where
  a : Lane
  b : Lane
  c : Lane
  ab : a≠b
  ac : a≠c
  bc : b≠c

namespace Frame

def fits (f : Lane→Bool) (k : Frame) : Prop := f k.a=true ∧ f k.b=true ∧ f k.c=false

theorem exhaustive (k : Frame) (i : Lane) : i=k.a ∨ i=k.b ∨ i=k.c := by
  have a := k.a.isLt
  have b := k.b.isLt
  have c := k.c.isLt
  have I := i.isLt
  have ab : k.a.val≠k.b.val := fun h => k.ab (Fin.ext h)
  have ac : k.a.val≠k.c.val := fun h => k.ac (Fin.ext h)
  have bc : k.b.val≠k.c.val := fun h => k.bc (Fin.ext h)
  have net : i.val=k.a.val ∨ i.val=k.b.val ∨ i.val=k.c.val := by omega
  rcases net with e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Fin.ext e))

theorem same {A B : Frame} (x : A.a=B.a) (y : A.b=B.b) (z : A.c=B.c) : A=B := by
  cases A
  cases B
  simp_all

theorem used_iff {k : Frame} {f : Lane→Bool} (hm : k.fits f) {i : Lane} :
    f i=true ↔ i=k.a ∨ i=k.b := by
  rcases k.exhaustive i with rfl|rfl|rfl
  · simp [hm.1]
  · simp [hm.2.1]
  · simp [hm.2.2,Ne.symm k.ac,Ne.symm k.bc]

theorem unused_iff {k : Frame} {f : Lane→Bool} (hm : k.fits f) {i : Lane} :
    f i=false ↔ i=k.c := by
  rcases k.exhaustive i with rfl|rfl|rfl
  · simp [hm.1,k.ac]
  · simp [hm.2.1,k.bc]
  · simp [hm.2.2]

def swap (k : Frame) (a b : Lane) : Frame where
  a := crossSwap a b k.a
  b := crossSwap a b k.b
  c := crossSwap a b k.c
  ab := fun e => k.ab ((crossSwap_invol a b k.a).symm.trans ((congrArg (crossSwap a b) e).trans (crossSwap_invol a b k.b)))
  ac := fun e => k.ac ((crossSwap_invol a b k.a).symm.trans ((congrArg (crossSwap a b) e).trans (crossSwap_invol a b k.c)))
  bc := fun e => k.bc ((crossSwap_invol a b k.b).symm.trans ((congrArg (crossSwap a b) e).trans (crossSwap_invol a b k.c)))

def faceSign (k : Frame) : Bool := parity3 k.a k.b k.c

theorem toggle (k : Frame) {a b : Lane} (ne : a≠b) : (k.swap a b).faceSign= !k.faceSign :=
  parity3_switched k.a k.b k.c a b k.ab k.ac k.bc ne

theorem close {A B : Frame} (c : A.c=B.c) (s : A.faceSign=B.faceSign) : A=B := by
  have e := parity3_close_fixed_missing A.a A.b A.c B.a B.b A.ab A.ac A.bc B.ab
    (by rw [c]; exact B.ac) (by rw [c]; exact B.bc)
    (by unfold faceSign at s; exact s.trans (congrArg (parity3 B.a B.b) c.symm))
  exact Frame.same e.1 e.2 c

end Frame

def absentLane (f : Lane→Bool) : Lane := if f 0=false then 0 else if f 1=false then 1 else 2

theorem from_two (f : Lane→Bool) (n : countThree f=2) : ∃ k : Frame, k.fits f := by
  cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2
  all_goals
    simp [countThree,bit,h₀,h₁,h₂] at n
  · exact ⟨⟨1,2,0,by decide,by decide,by decide⟩,h₁,h₂,h₀⟩
  · exact ⟨⟨0,2,1,by decide,by decide,by decide⟩,h₀,h₂,h₁⟩
  · exact ⟨⟨0,1,2,by decide,by decide,by decide⟩,h₀,h₁,h₂⟩

theorem absent_is_false (f : Lane→Bool) (n : countThree f=2) : f (absentLane f)=false := by
  cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;>
    simp [countThree,bit,h₀,h₁,h₂] at n <;> simp [absentLane,h₀,h₁,h₂]

theorem other_is_on {f : Lane→Bool} (n : countThree f=2) {i : Lane} (h : i≠absentLane f) :
    f i=true := by
  obtain ⟨k,hn⟩ := from_two f n
  have no := k.unused_iff hn |>.mp (absent_is_false f n)
  have iC : i≠k.c := fun e => h (e.trans no.symm)
  rcases k.exhaustive i with rfl|rfl|rfl
  · exact hn.1
  · exact hn.2.1
  · exact False.elim (iC rfl)

theorem missing_moves {L R S : Lane→Bool} (k : Frame) (lm : k.fits L)
    (rr : countThree R=2) (two : ∀ i, bit (L i)+bit (R i)+bit (S i)=2) :
    k.c≠absentLane R := by
  intro e
  have v := two k.c
  have a : R k.c=false := e.symm ▸ absent_is_false R rr
  simp [lm.2.2,a,bit] at v
  cases c : S k.c <;> simp [c] at v

def centerPaint (k : Frame) (d : Lane) : Bool := !(d==k.a)
def tipPaint (k : Frame) (d i : Lane) : Bool := !(i==k.a || (i==k.c && d==k.a))

theorem left_paints (k : Frame) (d : Lane) : tipPaint k d k.a=false ∧ tipPaint k d k.b=true := by
  simp [tipPaint,Ne.symm k.ab,k.bc]

theorem right_paints (k : Frame) (d : Lane) (ne : k.c≠d) :
    tipPaint k d (k.swap k.c d).a=false ∧ tipPaint k d (k.swap k.c d).b=true := by
  rcases k.exhaustive d with rfl|rfl|rfl
  · simp [Frame.swap,crossSwap,tipPaint,k.ac,k.bc,Ne.symm k.ab,Ne.symm k.ac]
  · simp [Frame.swap,crossSwap,tipPaint,k.ac,k.ab,k.bc,Ne.symm k.ac,Ne.symm k.ab]
  · exact False.elim (ne rfl)

theorem advance_match {R : Lane→Bool} (k : Frame) (rr : countThree R=2) :
    (k.swap k.c (absentLane R)).fits R := by
  let d := absentLane R
  have c : (k.swap k.c d).c=d := by simp [Frame.swap,crossSwap]
  have aa : (k.swap k.c d).a≠d := fun e => (k.swap k.c d).ac (e.trans c.symm)
  have bb : (k.swap k.c d).b≠d := fun e => (k.swap k.c d).bc (e.trans c.symm)
  exact ⟨other_is_on rr aa,other_is_on rr bb,c.symm ▸ absent_is_false R rr⟩

theorem spoke_paints {L R S : Lane→Bool} (k : Frame) (lm : k.fits L)
    (rr : countThree R=2) (two : ∀ i, bit (L i)+bit (R i)+bit (S i)=2)
    {i : Lane} (sp : S i=true) : tipPaint k (absentLane R) i=centerPaint k (absentLane R) := by
  by_cases q : i=k.c
  · subst i; simp [tipPaint,centerPaint,Ne.symm k.ac]
  · have z : i=absentLane R := by
      by_cases d : i=absentLane R
      · exact d
      · have left : L i=true := by
          cases v : L i
          · exact False.elim (q ((k.unused_iff lm).mp v))
          · rfl
        have right := other_is_on rr d
        have e := two i
        simp [left,right,sp,bit] at e
    rw [←z]
    simp [tipPaint,centerPaint,q]

#print axioms Frame.close
#print axioms spoke_paints
end LongCyclePartite.FlowerBase.CycleCut
