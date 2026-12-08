import Init

namespace LongCyclePartite.ResidueTwo

def inBundle {J V : Type} [BEq V] (L : List J) (ends : J → V×V) (bundle : V×V) : List J :=
  L.filter (fun j => ends j == bundle)

def allocate {J V : Type} [BEq V] [BEq J]
    (L : List J) (ends : J → V×V) (capacityRank : V → Nat) (e : J) : V :=
  let p := ends e
  if 2≤capacityRank p.1 then p.1
  else if 2≤capacityRank p.2 then p.2
  else if capacityRank p.1=0 then p.2
  else if capacityRank p.2=0 then p.1
  else if (inBundle L ends p).head? == some e then p.1 else p.2

theorem allocate_eligible {J V : Type} [BEq V] [BEq J]
    (L : List J) (ends : J → V×V) (cap : V → Nat) (e : J)
    (available : 1≤cap (ends e).1 ∨ 1≤cap (ends e).2) :
    (allocate L ends cap e=(ends e).1 ∨ allocate L ends cap e=(ends e).2) ∧
      1≤cap (allocate L ends cap e) := by
  unfold allocate
  dsimp
  split
  · exact ⟨Or.inl rfl,by omega⟩
  · split
    · exact ⟨Or.inr rfl,by omega⟩
    · split
      · exact ⟨Or.inr rfl,by omega⟩
      · split
        · exact ⟨Or.inl rfl,by omega⟩
        · split
          · exact ⟨Or.inl rfl,by omega⟩
          · exact ⟨Or.inr rfl,by omega⟩

theorem only_low_priority {J V : Type} [BEq V] [BEq J]
    (L : List J) (ends : J → V×V) (cap : V → Nat) (e : J)
    (one : cap (allocate L ends cap e)=1) :
    cap (ends e).1<2 ∧ cap (ends e).2<2 := by
  unfold allocate at one
  dsimp at one
  split at one
  · omega
  · split at one <;> omega

private theorem nonHeads_unique {J : Type} {K : List J} (size : K.length≤2)
    {e f : J} (em : e∈K) (fm : f∈K)
    (eh : K.head?≠some e) (fh : K.head?≠some f) : e=f := by
  cases K with
  | nil => cases em
  | cons a q =>
    cases q with
    | nil =>
      have e : e=a := List.mem_singleton.mp em
      exact False.elim (eh (congrArg some e.symm))
    | cons b r =>
      cases r with
      | nil =>
        have ep : e=a ∨ e=b := by simpa using em
        have fp : f=a ∨ f=b := by simpa using fm
        have en : e≠a := fun h => eh (congrArg some h.symm)
        have fn : f≠a := fun h => fh (congrArg some h.symm)
        exact (ep.resolve_left en).trans (fp.resolve_left fn).symm
      | cons c t => simp at size

theorem allocate_low_once {J V : Type} [BEq V] [LawfulBEq V] [BEq J] [LawfulBEq J]
    (L : List J) (ends : J → V×V) (cap : V → Nat)
    (available : ∀ e∈L, 1≤cap (ends e).1 ∨ 1≤cap (ends e).2)
    (noLoop : ∀ e∈L, (ends e).1≠(ends e).2)
    (sameBundle : ∀ {e f x}, e∈L → f∈L → cap x=1 →
      (x=(ends e).1 ∨ x=(ends e).2) → (x=(ends f).1 ∨ x=(ends f).2) →
      cap (ends e).1<2 → cap (ends e).2<2 → cap (ends f).1<2 → cap (ends f).2<2 →
      ends e=ends f)
    (duplicated : ∀ {e f}, e∈L → f∈L → e≠f → ends e=ends f →
      1≤cap (ends e).1 ∧ 1≤cap (ends e).2)
    (bundleSize : ∀ {e}, e∈L → (cap (ends e).1=1 ∨ cap (ends e).2=1) →
      (inBundle L ends (ends e)).length≤2)
    {e f : J} {x : V} (em : e∈L) (fm : f∈L) (one : cap x=1)
    (ee : allocate L ends cap e=x) (ff : allocate L ends cap f=x) :
    e=f := by
  by_cases eq : e=f
  · exact eq
  have se := (allocate_eligible L ends cap e (available e em)).1
  have sf := (allocate_eligible L ends cap f (available f fm)).1
  rw [ee] at se
  rw [ff] at sf
  have loe := only_low_priority L ends cap e (ee.symm ▸ one)
  have lof := only_low_priority L ends cap f (ff.symm ▸ one)
  have same := sameBundle em fm one se sf loe.1 loe.2 lof.1 lof.2
  have filled := duplicated em fm eq same
  have a : cap (ends e).1=1 := by omega
  have b : cap (ends e).2=1 := by omega
  let K := inBundle L ends (ends e)
  have r₁ : e∈K := List.mem_filter.mpr ⟨em,by simp⟩
  have r₂ : f∈K := List.mem_filter.mpr ⟨fm,by simp [same]⟩
  have p : (if K.head?==some e then (ends e).1 else (ends e).2)=x := by
    simpa [allocate,a,b,K] using ee
  have q : (if K.head?==some f then (ends e).1 else (ends e).2)=x := by
    simp only [allocate,same.symm] at ff
    simpa [K,a,b] using ff
  by_cases xe : K.head?=some e <;> by_cases xf : K.head?=some f
  · exact Option.some.inj (xe.symm.trans xf)
  · rw [if_pos (beq_iff_eq.mpr xe)] at p
    rw [if_neg (fun h => xf (beq_iff_eq.mp h))] at q
    exact False.elim (noLoop e em (p.trans q.symm))
  · rw [if_neg (fun h => xe (beq_iff_eq.mp h))] at p
    rw [if_pos (beq_iff_eq.mpr xf)] at q
    exact False.elim (noLoop e em (q.trans p.symm))
  · exact nonHeads_unique (bundleSize em (Or.inl a)) r₁ r₂ xe xf

#print axioms allocate_eligible
#print axioms allocate_low_once
end LongCyclePartite.ResidueTwo
