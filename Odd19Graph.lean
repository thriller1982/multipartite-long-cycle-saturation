import SparseFlexEdges
import FinCycleCheck

namespace LongCyclePartite.Odd19
open Alternating (enum enum_mem)
open FinCycleCheck

def coreEdges : List (Fin 25×Fin 25) :=
  [(0,10),(1,10),(1,11),(2,11),(2,12),(3,12),(3,13),(4,13),(4,14),(0,14),
   (5,15),(7,15),(6,16),(8,16),(7,17),(9,17),(8,18),(5,18),(9,19),(6,19),
   (0,20),(5,20),(1,21),(6,21),(2,22),(7,22),(3,23),(8,23),(4,24),(9,24)]

def adjB (a b : Fin 25) : Bool := coreEdges.contains (a,b) || coreEdges.contains (b,a)
def adj (a b : Fin 25) : Prop := adjB a b = true
instance (a b : Fin 25) : Decidable (adj a b) := inferInstanceAs (Decidable (adjB a b = true))

theorem complete (a b : Fin 25) : adj a b ↔ (a,b)∈coreEdges ∨ (b,a)∈coreEdges := by
  simp [adj,adjB]

theorem symm {a b : Fin 25} (e : adj a b) : adj b a :=
  (complete b a).mpr ((complete a b).mp e).symm

def highFlag (a : Fin 25) : Bool := decide (a.val<10)

def need (a b : Fin 25) : Nat :=
  if a.val<b.val ∧ 10≤b.val then if adj a b then 18 else 19 else 0

abbrev Wit := Fin 25 × Nat × List (Fin 25)

def rowCovers (a : Fin 25) (pairs : List (Fin 25×Nat)) : Bool :=
  (enum 25).all (fun b => need a b == 0 || pairs.any (fun w => w.1==b && decide (need a b≤w.2)))

def witShape (a : Fin 25) (w : Wit) : Bool :=
  decide (w.2.1≤w.2.2.length) && nodupOK w.2.2 && w.2.2.head?==some a &&
  w.2.2.getLast?==some w.1 && chainOK adjB w.2.2

theorem from_row {a b : Fin 25} {row : List Wit}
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



#print axioms from_row
end LongCyclePartite.Odd19