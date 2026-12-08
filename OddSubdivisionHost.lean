import OddSubdivisionPaths

namespace LongCyclePartite.TwinTransfer.OddSubdivision
open Alternating (enum enum_mem enum_nodup)
open EdgeLists (map_nd append_nd)

variable {r s : Nat} (D : Base r s)

def color {k : Nat} (hk : 3≤k) : Vertex r s → Fin k
  | .inl _ => ⟨0,by omega⟩
  | .inr i => ⟨i.val%(k-1)+1, by have := Nat.mod_lt i.val (show 0<k-1 by omega); omega⟩

def embed {k n : Nat} (hk : 3≤k) (old : r≤n) (mid : s≤2*n) :
    Vertex r s → LongCyclePartite.Vertex k n
  | .inl x => (color hk (.inl x : Vertex r s), ⟨x.val, Nat.lt_of_lt_of_le x.isLt old⟩)
  | .inr i => (color hk (.inr i : Vertex r s), ⟨i.val/(k-1), by
      have il := i.isLt
      have bound := Nat.div_mul_le_self i.val (k-1)
      have twice := Nat.mul_le_mul_right (i.val/(k-1)) (by omega : 2≤k-1)
      rw [Nat.mul_comm (k-1)] at twice
      omega⟩)

theorem embed_inj {k n : Nat} (hk : 3≤k) (old : r≤n) (mid : s≤2*n) {a b : Vertex r s}
    (e : embed hk old mid a = embed hk old mid b) : a=b := by
  have co := congrArg (fun x : LongCyclePartite.Vertex k n => x.1.val) e
  have pos := congrArg (fun x : LongCyclePartite.Vertex k n => x.2.val) e
  cases a <;> cases b <;> simp [embed,color] at co pos ⊢
  · exact Fin.ext pos
  · rename_i i j
    apply Fin.ext
    have a := Nat.mod_add_div i.val (k-1)
    have b := Nat.mod_add_div j.val (k-1)
    have m : i.val%(k-1)=j.val%(k-1) := by omega
    rw [m,pos] at a
    exact a.symm.trans b

theorem partite {k : Nat} (hk : 3≤k) {a b : Vertex r s} (e : adj D a b) :
    color hk a ≠ color hk b := by
  intro h
  have co := congrArg Fin.val h
  cases a <;> cases b <;> simp [adj,color] at e co <;> omega

private theorem rotated_inj {k a b : Nat} (hk : 3≤k) (pa : 0<a) (pb : 0<b) (an : a<k)
    (bn : b<k) (eq : a%(k-1)=b%(k-1)) : a=b := by
  by_cases a₀ : a<k-1 <;> by_cases b₀ : b<k-1
  · simpa [Nat.mod_eq_of_lt a₀,Nat.mod_eq_of_lt b₀] using eq
  · have eb : b=k-1 := by omega
    rw [eb,Nat.mod_self,Nat.mod_eq_of_lt a₀] at eq
    omega
  · have ea : a=k-1 := by omega
    rw [ea,Nat.mod_self,Nat.mod_eq_of_lt b₀] at eq
    omega
  · omega

def supportIndex {k : Nat} (hk : 3≤k) (ub : k≤s) (c : Fin k) : Fin s :=
  if c.val = 0 then ⟨k-1,by omega⟩
  else ⟨c.val%(k-1), Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩

theorem support_inj {k : Nat} (hk : 3≤k) (ub : k≤s) {a b : Fin k}
    (e : supportIndex hk ub a = supportIndex hk ub b) : a=b := by
  have h := congrArg Fin.val e
  have aa := a.isLt
  have bb := b.isLt
  apply Fin.ext
  by_cases za : a.val=0 <;> by_cases zb : b.val=0
  · omega
  · have m := Nat.mod_lt b.val (show 0<k-1 by omega)
    simp [supportIndex,za,zb] at h
    omega
  · have m := Nat.mod_lt a.val (show 0<k-1 by omega)
    simp [supportIndex,za,zb] at h
    omega
  · apply rotated_inj hk (by omega) (by omega) aa bb
    simpa [supportIndex,za,zb] using h

theorem support_elsewhere {k : Nat} (hk : 3≤k) (ub : k≤s) (c : Fin k) :
    color hk (.inr (supportIndex hk ub c) : Vertex r s) ≠ c := by
  intro e
  have co := congrArg Fin.val e
  have cc := c.isLt
  by_cases z : c.val=0
  · simp [color,z] at co
  · have m := Nat.mod_lt c.val (show 0<k-1 by omega)
    simp [color,supportIndex,z,Nat.mod_eq_of_lt m] at co
    by_cases h : c.val < k-1
    · rw [Nat.mod_eq_of_lt h] at co
      omega
    · have h' : c.val=k-1 := by omega
      rw [h',Nat.mod_self] at co
      omega

def vertices (r s : Nat) : List (Vertex r s) :=
  (enum r).map Sum.inl ++ (enum s).map Sum.inr

theorem vertices_all (x : Vertex r s) : x∈vertices r s := by
  cases x <;> simp [vertices,List.mem_map,enum_mem]

theorem vertices_nd : (vertices r s).Nodup := by
  unfold vertices
  refine append_nd (map_nd _ (fun h => Sum.inl.inj h) (enum_nodup r))
    (map_nd _ (fun h => Sum.inr.inj h) (enum_nodup s)) ?_
  intro a ha b hb e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  cases e

def side (right : Bool) (i : Fin s) : Vertex r s × Vertex r s :=
  (.inl (if right then (D.endpoints i).2 else (D.endpoints i).1), .inr i)

def edges : List (Vertex r s × Vertex r s) :=
  (enum s).map (side D false) ++ (enum s).map (side D true)

theorem edges_nd : (edges D).Nodup := by
  have inject (right : Bool) : ∀ {x y : Fin s}, side D right x=side D right y → x=y :=
    fun h => Sum.inr.inj (congrArg Prod.snd h)
  unfold edges
  refine append_nd (map_nd _ (inject false) (enum_nodup s))
    (map_nd _ (inject true) (enum_nodup s)) ?_
  intro a ha b hb e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  have ij : i=j := Sum.inr.inj (congrArg Prod.snd e)
  subst j
  exact D.endsDiff i (Sum.inl.inj (congrArg Prod.fst e))

private theorem directed {x y : Vertex r s} (m : (x,y)∈edges D) :
    ∃ i, y=.inr i ∧ ∃ a, x=.inl a ∧ on D i a := by
  rcases List.mem_append.mp m with e|e
  · obtain ⟨i,_,eq⟩ := List.mem_map.mp e
    exact ⟨i,(congrArg Prod.snd eq).symm,_,(congrArg Prod.fst eq).symm,Or.inl rfl⟩
  · obtain ⟨i,_,eq⟩ := List.mem_map.mp e
    exact ⟨i,(congrArg Prod.snd eq).symm,_,(congrArg Prod.fst eq).symm,Or.inr rfl⟩

theorem edges_norev (x y : Vertex r s) (m : (x,y)∈edges D) : (y,x)∉edges D := by
  intro rev
  obtain ⟨_,hy,_,_,_⟩ := directed D m
  obtain ⟨_,_,_,gy,_⟩ := directed D rev
  cases hy.symm.trans gy

theorem edges_complete (x y : Vertex r s) : adj D x y ↔ (x,y)∈edges D ∨ (y,x)∈edges D := by
  have addEdge (a : Fin r) (i : Fin s) (onEdge : on D i a) :
      (Sum.inl a,Sum.inr i)∈edges D := by
    rcases onEdge with rfl|rfl
    · exact List.mem_append_left _ (List.mem_map_of_mem (side D false) (enum_mem i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (side D true) (enum_mem i))
  constructor
  · intro e
    cases x <;> cases y
    · exact False.elim e
    · exact Or.inl (addEdge _ _ e)
    · exact Or.inr (addEdge _ _ e)
    · exact False.elim e
  · rintro (e|e)
    · obtain ⟨i,rfl,a,rfl,h⟩ := directed D e
      exact h
    · obtain ⟨i,rfl,a,rfl,h⟩ := directed D e
      exact h

#print axioms embed_inj
#print axioms support_elsewhere
#print axioms edges_complete
end LongCyclePartite.TwinTransfer.OddSubdivision
