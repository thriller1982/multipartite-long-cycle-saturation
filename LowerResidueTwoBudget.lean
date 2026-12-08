import Init

namespace LongCyclePartite.ResidueTwo

def capacity (simple parallel : Nat) : Nat :=
  if simple = 2 then 2 * (parallel - 1) else 2 * parallel

def allowed (simple parallel got : Nat) : Prop :=
  2 ≤ simple ∧ got ≤ parallel ∧
    (simple = 2 → 1 ≤ parallel ∧
      (parallel = 1 → got = 0) ∧ (parallel = 2 → got ≤ 1))

theorem slot_bound {simple parallel got : Nat} (ok : allowed simple parallel got) :
    got ≤ 3 * (capacity simple parallel - got) := by
  obtain ⟨hd,hp,hs⟩ := ok
  by_cases h : simple = 2
  · obtain ⟨low,h1,h2⟩ := hs h
    simp only [capacity,if_pos h]
    by_cases one : parallel = 1
    · have zero := h1 one
      omega
    · by_cases two : parallel = 2
      · have le := h2 two
        omega
      · omega
  · simp only [capacity,if_neg h]
    omega

theorem slot_nonzero_eq {simple parallel got : Nat} (ok : allowed simple parallel got)
    (equal : got = 3 * (capacity simple parallel - got)) (positive : 0 < got) :
    simple = 2 ∧ parallel = 3 ∧ got = 3 := by
  obtain ⟨hd,hp,hs⟩ := ok
  by_cases h : simple = 2
  · obtain ⟨low,h1,h2⟩ := hs h
    simp only [capacity,if_pos h] at equal
    by_cases one : parallel = 1
    · have zero := h1 one
      omega
    · by_cases two : parallel = 2
      · have le := h2 two
        omega
      · omega
  · simp only [capacity,if_neg h] at equal
    omega

theorem slot_zero_eq {simple parallel : Nat} (ok : allowed simple parallel 0)
    (equal : 0 = 3 * (capacity simple parallel - 0)) (small : simple ≤ 3) :
    simple + parallel = 3 := by
  obtain ⟨lo,_,hs⟩ := ok
  by_cases h : simple = 2
  · have hh := (hs h).1
    simp only [capacity,if_pos h] at equal
    omega
  · simp only [capacity,if_neg h] at equal
    omega

structure Slot where
  simple : Nat
  parallel : Nat
  got : Nat
  valid : allowed simple parallel got

def Slot.slack (x : Slot) := capacity x.simple x.parallel - x.got
def Slot.highExtra (x : Slot) := x.simple - 3
def Slot.extra (x : Slot) := x.simple + x.parallel - 3

theorem slot_account (x : Slot) : 2*x.extra = x.got+x.slack+2*x.highExtra := by
  have hd := x.valid.1
  have hp := x.valid.2.1
  by_cases h : x.simple=2
  · obtain ⟨lo,h1,h2⟩ := x.valid.2.2 h
    simp only [Slot.extra,Slot.slack,Slot.highExtra,capacity,if_pos h]
    by_cases one : x.parallel=1
    · have e := h1 one
      omega
    · omega
  · simp only [Slot.extra,Slot.slack,Slot.highExtra,capacity,if_neg h]
    omega

theorem charge_sum (L : List Slot) :
    (L.map Slot.got).sum ≤ 3*(L.map Slot.slack).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have h := slot_bound x.valid
    change x.got ≤ 3*x.slack at h
    simp only [List.map_cons,List.sum_cons]
    omega

theorem account_sum (L : List Slot) :
    2*(L.map Slot.extra).sum =
      (L.map Slot.got).sum+(L.map Slot.slack).sum+2*(L.map Slot.highExtra).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have h := slot_account x
    simp only [List.map_cons,List.sum_cons]
    omega

theorem tight_slots (L : List Slot)
    (eq : (L.map Slot.got).sum = 3*(L.map Slot.slack).sum)
    (hi : (L.map Slot.highExtra).sum = 0) :
    ∀ x ∈ L, (x.got=0 ∧ x.simple+x.parallel=3) ∨
      (x.got=3 ∧ x.simple=2 ∧ x.parallel=3) := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have q := charge_sum xs
    have p := slot_bound a.valid
    change a.got ≤ 3*a.slack at p
    simp only [List.map_cons,List.sum_cons] at eq hi
    have localEq : a.got = 3*a.slack := by omega
    have tailEq : (xs.map Slot.got).sum = 3*(xs.map Slot.slack).sum := by omega
    have tailHi : (xs.map Slot.highExtra).sum=0 := by omega
    have low : a.simple≤3 := by change a.simple-3+_ = _ at hi; omega
    intro x hm
    rcases List.mem_cons.mp hm with hx|ht
    · subst x
      by_cases e : a.got=0
      · have va : allowed a.simple a.parallel 0 := e ▸ a.valid
        have la : 0=3*(capacity a.simple a.parallel-0) := by
          simpa only [Slot.slack,e] using localEq
        exact Or.inl ⟨e,slot_zero_eq va la low⟩
      · obtain ⟨hq,hp,hg⟩ := slot_nonzero_eq a.valid localEq (by omega)
        exact Or.inr ⟨hg,hq,hp⟩
    · exact ih tailEq tailHi x ht

theorem tight_global (L : List Slot) (D t δ : Nat)
    (charge : (L.map Slot.got).sum=D) (excess : (L.map Slot.extra).sum=t)
    (balance : 2*t=D+δ) (tight : D=3*δ) :
    ∀ x ∈ L, (x.got=0 ∧ x.simple+x.parallel=3) ∨
      (x.got=3 ∧ x.simple=2 ∧ x.parallel=3) := by
  have c := charge_sum L
  have a := account_sum L
  rw [charge,excess] at a
  rw [charge] at c
  apply tight_slots L <;> omega

theorem separate_classes {N t j : Nat} (room : 8≤N) (cap : t≤4)
    (outside : 1≤j ∧ j≤3) (cost : j*(N-j-3)≤t) :
    N=8 ∧ t=4 ∧ j=1 := by
  have js : j=1 ∨ j=2 ∨ j=3 := by omega
  rcases js with rfl|rfl|rfl
  · simp only [Nat.one_mul] at cost
    omega
  · omega
  · omega

theorem residual_cases {s N t D δ : Nat}
    (smin : 5≤s) (size : N+t=2*s+2) (defect : 2*t=D+δ)
    (small : δ≤2) (charge : D≤3*δ) (left : 2≤D) :
    (δ=2 ∧ t≤4 ∧ 8≤N) ∨ (δ=1 ∧ D=3 ∧ t=2 ∧ N=2*s) := by
  omega

#print axioms slot_bound
#print axioms slot_nonzero_eq
#print axioms slot_account
#print axioms tight_global
#print axioms separate_classes
#print axioms residual_cases

end LongCyclePartite.ResidueTwo
