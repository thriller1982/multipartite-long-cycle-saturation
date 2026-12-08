import LowerEvenMain

namespace LongCyclePartite.TwinTransfer
open LowerPath (EdgeEq)

inductive Point (r s : Nat) where
  | old : Fin r → Point r s
  | mid : Fin s → Point r s
  | twin : Point r s
  | relayOne : Point r s
  | relayTwo : Point r s
deriving DecidableEq

structure Base (r s : Nat) where
  fewOld : 8≤r
  fewEdges : 3≤s
  endpoints : Fin s → Fin r×Fin r
  endsDiff : ∀ i, (endpoints i).1≠(endpoints i).2
  noMulti : ∀ {i j}, EdgeEq (endpoints i).1 (endpoints i).2 (endpoints j) → i=j

variable {r s : Nat} (D : Base r s)

def special : Fin s := ⟨0,by have := D.fewEdges; omega⟩
def rootZero : Fin s := ⟨1,by have := D.fewEdges; omega⟩
def rootOne : Fin s := ⟨2,by have := D.fewEdges; omega⟩

theorem rootZero_special : rootZero D ≠ special D := by
  intro t
  have e := congrArg Fin.val t
  simp [rootZero,special] at e
theorem rootOne_special : rootOne D ≠ special D := by
  intro t
  have e := congrArg Fin.val t
  simp [rootOne,special] at e
theorem rootZero_one : rootZero D ≠ rootOne D := by
  intro t
  have e := congrArg Fin.val t
  simp [rootZero,rootOne] at e

def on (i : Fin s) (x : Fin r) : Prop := x=(D.endpoints i).1 ∨ x=(D.endpoints i).2
def oldWhen (ok : Fin s → Prop) (x y : Fin r) : Prop :=
  ∃ e, ok e ∧ EdgeEq x y (D.endpoints e)
def oldAdj (x y : Fin r) : Prop := oldWhen D (fun _ => True) x y
def omitOne (i : Fin s) (x y : Fin r) : Prop := oldWhen D (fun j => j≠i) x y
def omitTwo (i j : Fin s) (x y : Fin r) : Prop := oldWhen D (fun e => e≠i ∧ e≠j) x y

structure Paths {r s : Nat} (D : Base r s) : Prop where
  forbids : ¬longCycle (oldAdj D) r
  edge_edge : ∀ i j, i≠j → ∃ x y, on D i x ∧ on D j y ∧
    longPath (omitTwo D i j) (r-1) x y
  old_edge_near : ∀ (i : Fin s) (x : Fin r), on D i x →
    ∃ y, on D i y ∧ longPath (omitOne D i) (r-1) x y
  old_edge_far : ∀ (i : Fin s) (x : Fin r), ¬on D i x →
    ∃ y, on D i y ∧ longPath (omitOne D i) r x y

def adj : Point r s → Point r s → Prop
  | .old x, .mid i => on D i x
  | .mid i, .old x => on D i x
  | .old x, .twin => on D (special D) x
  | .twin, .old x => on D (special D) x
  | .mid i, .relayOne => i=rootOne D
  | .relayOne, .mid i => i=rootOne D
  | .mid i, .relayTwo => i=special D
  | .relayTwo, .mid i => i=special D
  | _, _ => False

theorem adj_sym {x y : Point r s} (e : adj D x y) : adj D y x := by
  cases x <;> cases y <;> exact e

theorem find_external_endpoint {i j : Fin s} (ne : i≠j) : ∃ x, on D i x ∧ ¬on D j x := by
  classical
  by_cases a : on D j (D.endpoints i).1 <;> by_cases b : on D j (D.endpoints i).2
  · have ee : EdgeEq (D.endpoints i).1 (D.endpoints i).2 (D.endpoints j) := by
      rcases a with a|a <;> rcases b with b|b
      · exact False.elim (D.endsDiff i (a.trans b.symm))
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
      · exact False.elim (D.endsDiff i (a.trans b.symm))
    exact False.elim (ne (D.noMulti ee))
  · exact ⟨_,Or.inr rfl,b⟩
  · exact ⟨_,Or.inl rfl,a⟩
  · exact ⟨_,Or.inl rfl,a⟩

def midLabel (useTwin : Bool) (i : Fin s) : Point r s :=
  if useTwin && decide (i=special D) then .twin else .mid i

theorem label_old_ne (useTwin : Bool) (i : Fin s) (x : Fin r) :
    midLabel D useTwin i ≠ .old x := by
  unfold midLabel
  split <;> intro e <;> cases e

theorem label_inj (useTwin : Bool) {i j : Fin s} (e : midLabel D useTwin i=midLabel D useTwin j) : i=j := by
  unfold midLabel at e
  split at e <;> split at e
  · rename_i h g
    simp at h g
    exact h.2.trans g.2.symm
  · cases e
  · cases e
  · exact Point.mid.inj e

theorem labeled_edge {useTwin : Bool} {i : Fin s} {x : Fin r} (o : on D i x) :
    adj D (.old x) (midLabel D useTwin i) := by
  unfold midLabel
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have d : i=special D := of_decide_eq_true h.2
    change on D (special D) x
    exact d ▸ o
  · exact o

theorem label_mid_low {useTwin : Bool} {i j : Fin s} (h : midLabel D useTwin i=.mid j) : i=j := by
  unfold midLabel at h
  split at h
  · cases h
  · exact Point.mid.inj h

theorem no_twin_label_false (i : Fin s) : midLabel D false i≠.twin := by
  simp [midLabel]

theorem no_original_special_label_true (i : Fin s) :
    midLabel D true i≠.mid (special D) := by
  intro h
  have e := label_mid_low D h
  subst i
  simp [midLabel] at h

theorem edgeEq_endpoints {x y : Fin r} {i : Fin s} (e : EdgeEq x y (D.endpoints i)) :
    on D i x ∧ on D i y := by
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨Or.inl a,Or.inr b⟩
  · exact ⟨Or.inr a,Or.inl b⟩

#print axioms find_external_endpoint
#print axioms labeled_edge
end LongCyclePartite.TwinTransfer