import LowerSerialPorts

namespace LongCyclePartite
namespace LowerPath

def countCharges {V J : Type} [BEq V] (tickets : List J) (assign : J → V) (x : V) : Nat :=
  (tickets.map fun i => hit x (assign i)).sum

theorem charges_sum {V J : Type} [BEq V] [LawfulBEq V]
    {xs : List V} (nd : xs.Nodup) {tickets : List J} {assign : J → V}
    (inside : ∀ i∈tickets, assign i∈xs) :
    (xs.map (countCharges tickets assign)).sum = tickets.length := by
  induction tickets with
  | nil =>
    have zero : ∀ (l : List V), (l.map (countCharges ([] : List J) assign)).sum=0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih => simpa [countCharges] using ih
    simpa using zero xs
  | cons i t ih =>
    have eq : countCharges (i::t) assign = (fun x => hit x (assign i)+countCharges t assign x) := rfl
    rw [eq,sum_add_map,sum_hit_present nd (inside i (by simp))]
    rw [ih (fun j jm => inside j (List.mem_cons_of_mem _ jm))]
    simp; omega

private theorem serial_sum {V : Type} (serial : V → Bool) (xs : List V) :
    (xs.map (highBit serial)).sum = (xs.filter serial).length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [high_cons_length]
    simp [ih]

private theorem map_sum_le {V : Type} {f g : V → Nat} {xs : List V}
    (ge : ∀ v∈xs, f v ≤ g v) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have e := ge a (by simp)
    have h := ih (fun v m => ge v (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem twice_sum {V : Type} (f : V → Nat) (xs : List V) :
    (xs.map (fun x => 2*f x)).sum = 2*(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp [ih]; omega

theorem parallel_charge_from_lists {V J : Type} [BEq V] [LawfulBEq V]
    {xs : List V} (nd : xs.Nodup) (extra : List (V×V))
    (endpoints : ∀ e∈extra, e.1∈xs ∧ e.2∈xs) (serial : V → Bool)
    (tickets : List J) (assign : J → V) (inside : ∀ i∈tickets, assign i∈xs)
    (inject_bundles : ∀ x∈xs, countCharges tickets assign x ≤ degreeAt extra x)
    (serial_nonzero : ∀ x∈xs, serial x → 1≤degreeAt extra x)
    (no_bad_charged : ∀ x∈xs, serial x → degreeAt extra x=1 → countCharges tickets assign x=0) :
    tickets.length + 2*(xs.filter serial).length ≤ 4*extra.length := by
  have bound : ∀ x∈xs, countCharges tickets assign x+2*highBit serial x≤2*degreeAt extra x := by
    intro x xm
    have low := inject_bundles x xm
    cases hs : serial x with
    | false => simp [highBit,hs]; omega
    | true =>
      simp [highBit,hs]
      have p := serial_nonzero x xm hs
      by_cases e : degreeAt extra x=1
      · have d := no_bad_charged x xm hs e
        omega
      · omega
  have h := map_sum_le bound
  rw [sum_add_map,charges_sum nd inside,twice_sum,serial_sum,twice_sum,degree_sum nd extra endpoints] at h
  omega

#print axioms charges_sum
#print axioms parallel_charge_from_lists
end LowerPath
end LongCyclePartite