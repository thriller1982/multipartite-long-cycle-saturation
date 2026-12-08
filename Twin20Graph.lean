import SparseFlexEdges
import FinCycleCheck

namespace LongCyclePartite.Twin20
open Alternating (enum enum_mem)
open FinCycleCheck

def coreEdges : List (Fin 28×Fin 28) :=
  [(1,10),(2,10),(2,11),(3,11),(3,12),(4,12),(4,13),(0,13),
   (5,14),(7,14),(6,15),(8,15),(7,16),(9,16),(8,17),(5,17),
   (9,18),(6,18),(0,19),(5,19),(1,20),(6,20),(2,21),(7,21),
   (3,22),(8,22),(4,23),(9,23),(0,24),(1,24),(0,25),(1,25),(26,11),(27,24)]

def adjB (a b : Fin 28) : Bool := coreEdges.contains (a,b) || coreEdges.contains (b,a)
def adj (a b : Fin 28) : Prop := adjB a b = true
instance (a b : Fin 28) : Decidable (adj a b) := inferInstanceAs (Decidable (adjB a b = true))

theorem complete (a b : Fin 28) : adj a b ↔ (a,b)∈coreEdges ∨ (b,a)∈coreEdges := by
  simp [adj,adjB]

theorem symm {a b : Fin 28} (e : adj a b) : adj b a :=
  (complete b a).mpr ((complete a b).mp e).symm

def color (a : Fin 28) : Fin 3 := if a.val<10 ∨ 26≤a.val then 0 else if a.val<24 then 1 else 2
def posVal (a : Fin 28) : Nat := if a.val<10 then a.val else if a.val<24 then a.val-10
  else if a.val<26 then a.val-24 else a.val-16

def embed {n : Nat} (hn : 14≤n) (a : Fin 28) : Vertex 3 n :=
  (color a,⟨posVal a,by have := a.isLt; unfold posVal; split <;> (try omega); all_goals (split <;> try omega); all_goals (split <;> omega)⟩)

private def recover (c : Fin 3) (p : Nat) : Nat :=
  if c=0 then (if p<10 then p else p+16) else if c=1 then p+10 else p+24

private theorem recover_embed (a : Fin 28) : recover (color a) (posVal a) = a.val := by
  have ha := a.isLt
  by_cases a₀ : a.val<10
  · simp [color,posVal,recover,a₀]
  by_cases a₁ : a.val<24
  · have hh : ¬26≤a.val := by omega
    simp [color,posVal,recover,a₀,a₁,hh]; omega
  by_cases a₂ : a.val<26
  · have hh : ¬26≤a.val := by omega
    simp [color,posVal,recover,a₀,a₁,a₂,hh]; omega
  · have hh : 26≤a.val := by omega
    have hh' : ¬a.val-16<10 := by omega
    simp [color,posVal,recover,a₀,a₁,a₂,hh,hh']; omega

theorem em_inj {n : Nat} {hn : 14≤n} {a b : Fin 28} (e : embed hn a = embed hn b) : a=b := by
  apply Fin.ext
  have hc : color a = color b := congrArg Prod.fst e
  have hp : posVal a = posVal b := congrArg (fun z : Vertex 3 n => z.2.val) e
  rw [←recover_embed a,←recover_embed b,hc,hp]

def support (c : Fin 3) : Fin 28 := if c=0 then 10 else if c=1 then 26 else 27

theorem three_cases (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by
  have e : x.val=0 ∨ x.val=1 ∨ x.val=2 := by have := x.isLt; omega
  exact e.elim (fun h => Or.inl (Fin.ext h))
    (fun h => h.elim (fun h => Or.inr (Or.inl (Fin.ext h))) (fun h => Or.inr (Or.inr (Fin.ext h))))

theorem support_inj {c d : Fin 3} (e : support c=support d) : c=d := by
  rcases three_cases c with rfl|rfl|rfl <;> rcases three_cases d with rfl|rfl|rfl <;> revert e <;> decide

theorem support_elsewhere (c : Fin 3) : color (support c)≠c := by
  rcases three_cases c with rfl|rfl|rfl <;> decide

def need (a b : Fin 28) : Nat :=
  max (if color a≠color b ∧ ¬adj a b then 20 else 0)
    (max (if (enum 3).any (fun c => decide (support c=a ∧ color b≠c ∧ support c≠b)) then 19 else 0)
      (if (enum 3).any (fun c => (enum 3).any (fun d => decide (support c=a ∧ support d=b ∧ c≠d)))
       then 18 else 0))

abbrev Wit := Fin 28 × Nat × List (Fin 28)

def rowCovers (a : Fin 28) (pairs : List (Fin 28×Nat)) : Bool :=
  (enum 28).all (fun b => need a b == 0 || pairs.any (fun w => w.1==b && decide (need a b≤w.2)))

def witShape (a : Fin 28) (w : Wit) : Bool :=
  decide (w.2.1≤w.2.2.length) && nodupOK w.2.2 && w.2.2.head?==some a &&
  w.2.2.getLast?==some w.1 && chainOK adjB w.2.2

theorem from_row {a b : Fin 28} {row : List Wit}
    (valid : rowCovers a (row.map fun w => (w.1,w.2.1)) = true)
    (shapes : row.all (witShape a) = true)
    {k : Nat} (pos : 0<k) (enough : k≤need a b) : longPath adj k a b := by
  have ok := List.all_eq_true.mp valid b (enum_mem b)
  have no : need a b ≠ 0 := by omega
  obtain ⟨p,hp,v⟩ : ∃ w∈(row.map fun w => (w.1,w.2.1)),
      (w.1==b && decide (need a b≤w.2)) = true := by
    exact List.any_eq_true.mp (by simpa [no] using ok)
  obtain ⟨⟨d,l,q⟩,hm,rfl⟩ := List.mem_map.mp hp
  have c : d=b ∧ need a b≤l := by simpa using v
  obtain ⟨rfl,ll⟩ := c
  have checked := List.all_eq_true.mp shapes _ hm
  have h : l≤q.length ∧ q.Nodup ∧ q.head?=some a ∧ q.getLast?=some d ∧ chainOK adjB q = true := by
    simpa [witShape,nodup_checked,and_assoc] using checked
  exact ⟨q,h.2.1,chain_checked adjB q h.2.2.2.2,h.2.2.1,h.2.2.2.1,by omega⟩

theorem need_missing {a b : Fin 28} (cc : color a≠color b) (no : ¬adj a b) : 20≤need a b := by
  unfold need
  rw [if_pos ⟨cc,no⟩]
  exact Nat.le_max_left _ _

theorem need_leaf (c : Fin 3) {b : Fin 28} (cc : color b≠c) (ne : support c≠b) :
    19≤need (support c) b := by
  have tt : (enum 3).any (fun d => decide (support d=support c ∧ color b≠d ∧ support d≠b)) = true :=
    List.any_eq_true.mpr ⟨c,enum_mem c,by simp [cc,ne]⟩
  unfold need
  rw [if_pos tt]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem need_support {c d : Fin 3} (ne : c≠d) : 18≤need (support c) (support d) := by
  have tt : (enum 3).any (fun i => (enum 3).any (fun j =>
      decide (support i=support c ∧ support j=support d ∧ i≠j))) = true :=
    List.any_eq_true.mpr ⟨c,enum_mem c,List.any_eq_true.mpr ⟨d,enum_mem d,by simp [ne]⟩⟩
  unfold need
  rw [if_pos tt]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

#print axioms from_row
end LongCyclePartite.Twin20