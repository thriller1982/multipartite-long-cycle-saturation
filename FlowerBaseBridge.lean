import TwinTransferMain

namespace LongCyclePartite.FlowerBase
open TwinTransfer (Base)
open LowerPath (EdgeEq)

def column {m : Nat} (i : Fin (6*m)) : Nat := i.val/6
def kind {m : Nat} (i : Fin (6*m)) : Nat := i.val%6

theorem col_lt {m : Nat} (i : Fin (6*m)) : column i<m := by
  have v := i.isLt
  have d := Nat.mod_add_div i.val 6
  unfold column
  omega

theorem kind_lt {m : Nat} (i : Fin (6*m)) : kind i<6 := Nat.mod_lt _ (by decide)

theorem coords_identify {m : Nat} {i j : Fin (6*m)}
    (col : column i=column j) (ty : kind i=kind j) : i=j := by
  have a := Nat.mod_add_div i.val 6
  have b := Nat.mod_add_div j.val 6
  change i.val/6=j.val/6 at col
  change i.val%6=j.val%6 at ty
  exact Fin.ext (by omega)

def nextColumn (m j : Nat) : Nat := if j+1=m then 0 else j+1
def swing (tip : Nat) : Nat := if tip=1 then 1 else 5-tip

theorem next_bound {m j : Nat} (hj : j<m) : nextColumn m j<m := by
  unfold nextColumn
  split <;> omega

theorem next_eq_mod {m j : Nat} (hj : j<m) : nextColumn m j=(j+1)%m := by
  unfold nextColumn
  split
  · rename_i h
    rw [h,Nat.mod_self]
  · symm
    apply Nat.mod_eq_of_lt
    omega

theorem no_short_column_cycle {m i j : Nat} (hm : 3≤m) (hi : i<m) (hj : j<m)
    (ij : i=nextColumn m j) (ji : j=nextColumn m i) : False := by
  unfold nextColumn at ij ji
  by_cases a : j+1=m <;> by_cases b : i+1=m <;> simp [a,b] at ij ji <;> omega

theorem no_column_loop {m i : Nat} (hm : 2≤m) (hi : i<m) :
    i≠ nextColumn m i := by
  intro eq
  unfold nextColumn at eq
  by_cases a : i+1=m <;> simp [a] at eq <;> omega

def leftCoord {m : Nat} (i : Fin (6*m)) : Nat×Nat :=
  (column i,if kind i<3 then 0 else kind i-2)

def rightCoord {m : Nat} (i : Fin (6*m)) : Nat×Nat :=
  if kind i<3 then (column i,kind i+1)
  else (nextColumn m (column i),if column i+1=m then swing (kind i-2) else kind i-2)

def flatten (a : Nat×Nat) := 4*a.1+a.2

private theorem left_bound {m : Nat} (i : Fin (6*m)) :
    (leftCoord i).1<m ∧ (leftCoord i).2<4 := by
  have h := kind_lt i
  exact ⟨col_lt i,by
    change (if kind i<3 then 0 else kind i-2)<4
    split <;> omega⟩

private theorem right_bound {m : Nat} (i : Fin (6*m)) :
    (rightCoord i).1<m ∧ 0<(rightCoord i).2 ∧ (rightCoord i).2<4 := by
  have h := kind_lt i
  unfold rightCoord
  split
  · exact ⟨col_lt i,by omega,by omega⟩
  · rename_i no
    refine ⟨next_bound (col_lt i),?_⟩
    change 0<(if column i+1=m then swing (kind i-2) else kind i-2) ∧
        (if column i+1=m then swing (kind i-2) else kind i-2)<4
    split <;> (try simp only [swing]) <;> (try split) <;> omega

private theorem flatten_inj {a b : Nat×Nat} (ha : a.2<4) (hb : b.2<4)
    (eq : flatten a=flatten b) : a=b := by
  unfold flatten at eq
  exact Prod.ext (by omega) (by omega)

def endpointMap {m : Nat} (i : Fin (6*m)) : Fin (4*m)×Fin (4*m) :=
  (⟨flatten (leftCoord i),by
    have h := left_bound i
    unfold flatten
    omega⟩,
   ⟨flatten (rightCoord i),by
    have h := right_bound i
    unfold flatten
    omega⟩)

theorem flower_end_distinct {m : Nat} (hm : 5≤m) (i : Fin (6*m)) :
    (endpointMap i).1≠(endpointMap i).2 := by
  intro e
  have eq := flatten_inj (left_bound i).2 (right_bound i).2.2 (congrArg Fin.val e)
  by_cases spoke : kind i<3
  · have eq' := congrArg Prod.snd eq
    simp [leftCoord,rightCoord,spoke] at eq' <;> omega
  · have eq' := congrArg Prod.fst eq
    simp [leftCoord,rightCoord,spoke] at eq'
    exact no_column_loop (by omega) (col_lt i) eq'

private theorem unswapped_coords {m : Nat} {i j : Fin (6*m)}
    (le : leftCoord i=leftCoord j) (re : rightCoord i=rightCoord j) : i=j := by
  apply coords_identify
  · exact congrArg Prod.fst le
  · have tip := congrArg Prod.snd le
    have nextTip := congrArg Prod.snd re
    by_cases u : kind i<3 <;> by_cases v : kind j<3
    · simp [rightCoord,u,v] at nextTip
      omega
    · simp [leftCoord,u,v] at tip
      omega
    · simp [leftCoord,u,v] at tip
      omega
    · simp [leftCoord,u,v] at tip
      omega

private theorem swapped_coords_impossible {m : Nat} (hm : 5≤m) {i j : Fin (6*m)}
    (le : leftCoord i=rightCoord j) (re : rightCoord i=leftCoord j) : False := by
  have nonI : ¬kind i<3 := by
    intro e
    have h := congrArg Prod.snd le
    simp [leftCoord,e] at h
    have p := (right_bound j).2.1
    omega
  have nonJ : ¬kind j<3 := by
    intro e
    have h := congrArg Prod.snd re
    simp [leftCoord,e] at h
    have p := (right_bound i).2.1
    omega
  have li := congrArg Prod.fst le
  have ri := congrArg Prod.fst re
  simp [leftCoord,rightCoord,nonI,nonJ] at li ri
  exact no_short_column_cycle (by omega) (col_lt i) (col_lt j) li ri.symm

theorem flower_no_multiple {m : Nat} (hm : 5≤m) {i j : Fin (6*m)}
    (eq : EdgeEq (endpointMap i).1 (endpointMap i).2 (endpointMap j)) : i=j := by
  rcases eq with ⟨a,b⟩|⟨a,b⟩
  · exact unswapped_coords
      (flatten_inj (left_bound i).2 (left_bound j).2 (congrArg Fin.val a))
      (flatten_inj (right_bound i).2.2 (right_bound j).2.2 (congrArg Fin.val b))
  · exact False.elim (swapped_coords_impossible hm
      (flatten_inj (left_bound i).2 (right_bound j).2.2 (congrArg Fin.val a))
      (flatten_inj (right_bound i).2.2 (left_bound j).2 (congrArg Fin.val b)))

def flowerBase {m : Nat} (hm : 5≤m) : Base (4*m) (6*m) where
  fewOld := by omega
  fewEdges := by omega
  endpoints := endpointMap
  endsDiff := flower_end_distinct hm
  noMulti := flower_no_multiple hm

theorem flower_exact_from_path_properties {m n : Nat} (hm : 5≤m)
    (P : TwinTransfer.Paths (flowerBase hm)) (hn : 6*m-1≤n) :
    (∃ G : HostSubgraph 3 n, saturated G (8*m) ∧ LowerPath.edgeCount G=3*n+2*m+1) ∧
    (∀ G : HostSubgraph 3 n, saturated G (8*m) → 3*n+2*m+1≤LowerPath.edgeCount G) := by
  constructor
  · have old : 4*m+2≤n := by omega
    obtain ⟨G,sa,e⟩ := TwinTransfer.twin_transfer_explicit (flowerBase hm) P old hn
    have re : 2*(4*m)=8*m := by omega
    rw [re] at sa
    exact ⟨G,sa,by omega⟩
  · intro G sa
    have eq : 8*m=4*(2*m) := by omega
    rw [eq] at sa
    exact LowerPath.even_excess_edgeCount G sa (by decide) (by omega) (by omega)

#print axioms flower_end_distinct
#print axioms flower_no_multiple
#print axioms flower_exact_from_path_properties
end LongCyclePartite.FlowerBase