import FinCycleCheck
namespace LongCyclePartite
namespace SparseTransfer
namespace Petersen
open Alternating (enum enum_mem)
open FinCycleCheck

def coreEdges : List (Fin 10 × Fin 10) := [(0,1),(5,7),(0,5),(1,2),(6,8),(1,6),(2,3),(7,9),(2,7),(3,4),(8,5),(3,8),(4,0),(9,6),(4,9)]

def adjB (x y : Fin 10) : Bool := coreEdges.contains (x,y) || coreEdges.contains (y,x)
def adj (x y : Fin 10) : Prop := adjB x y = true

theorem complete (u v : Fin 10) :
    adj u v ↔ (u,v) ∈ coreEdges ∨ (v,u) ∈ coreEdges := by
  simp [adj,adjB]

theorem symm {u v : Fin 10} (e : adj u v) : adj v u :=
  (complete v u).mpr ((complete u v).mp e).symm

theorem edge_nd : coreEdges.Nodup := by decide

theorem edge_norev (u v : Fin 10) : (u,v) ∈ coreEdges → (v,u) ∉ coreEdges := by
  have hc : (enum 10).all (fun u => (enum 10).all (fun v =>
      !coreEdges.contains (u,v) || !coreEdges.contains (v,u))) = true := by decide
  have hh := all_pairs hc u v
  have h : ¬(u,v) ∈ coreEdges ∨ ¬(v,u) ∈ coreEdges := by simpa using hh
  exact fun hm => h.resolve_left (fun hn => hn hm)

def places : List (Fin 3 × Fin 4) := [(0,0),(1,0),(0,1),(1,1),(2,0),(1,2),(0,2),(2,1),(2,2),(1,3)]
def place (x : Fin 10) : Fin 3 × Fin 4 := places[x.val]?.getD (0,0)
def support (u : Fin 3) : Fin 10 := ([1,4,0] : List (Fin 10))[u.val]?.getD 0

def embed {n : Nat} (hn : 4 ≤ n) (x : Fin 10) : Vertex 3 n :=
  ((place x).1,⟨(place x).2.val,Nat.lt_of_lt_of_le (place x).2.isLt hn⟩)

def neighbors (x : Fin 10) : List (Fin 10) :=
    ([[1,5,4],[0,2,6],[1,3,7],[2,4,8],[3,0,9],[7,0,8],[8,1,9],[5,9,2],[6,5,3],[7,6,4]] : List (List (Fin 10)))[x.val]?.getD []

private theorem nrow0 : (enum 10).all (fun v =>
    ((neighbors 0).contains v) == adjB 0 v) = true := by decide
private theorem nrow1 : (enum 10).all (fun v =>
    ((neighbors 1).contains v) == adjB 1 v) = true := by decide
private theorem nrow2 : (enum 10).all (fun v =>
    ((neighbors 2).contains v) == adjB 2 v) = true := by decide
private theorem nrow3 : (enum 10).all (fun v =>
    ((neighbors 3).contains v) == adjB 3 v) = true := by decide
private theorem nrow4 : (enum 10).all (fun v =>
    ((neighbors 4).contains v) == adjB 4 v) = true := by decide
private theorem nrow5 : (enum 10).all (fun v =>
    ((neighbors 5).contains v) == adjB 5 v) = true := by decide
private theorem nrow6 : (enum 10).all (fun v =>
    ((neighbors 6).contains v) == adjB 6 v) = true := by decide
private theorem nrow7 : (enum 10).all (fun v =>
    ((neighbors 7).contains v) == adjB 7 v) = true := by decide
private theorem nrow8 : (enum 10).all (fun v =>
    ((neighbors 8).contains v) == adjB 8 v) = true := by decide
private theorem nrow9 : (enum 10).all (fun v =>
    ((neighbors 9).contains v) == adjB 9 v) = true := by decide

theorem neighbor_adj {x y : Fin 10} : y ∈ neighbors x ↔ adj x y := by
  have row : (enum 10).all (fun v => ((neighbors x).contains v) == adjB x v) = true := by
    rcases ten_cases x with h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact nrow0
    · rw [h]; exact nrow1
    · rw [h]; exact nrow2
    · rw [h]; exact nrow3
    · rw [h]; exact nrow4
    · rw [h]; exact nrow5
    · rw [h]; exact nrow6
    · rw [h]; exact nrow7
    · rw [h]; exact nrow8
    · rw [h]; exact nrow9
  have h := List.all_eq_true.mp row y (enum_mem y)
  cases e : adjB x y <;> simp_all [adj]

end Petersen
end SparseTransfer
end LongCyclePartite