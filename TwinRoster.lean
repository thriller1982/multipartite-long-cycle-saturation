import TwinCycleProjection
import SparseTypedEdges

namespace LongCyclePartite.TwinTransfer
open Alternating (enum enum_mem enum_nodup enum_length)
open EdgeLists (map_nd append_nd)

variable {r s : Nat} (D : Base r s)

def vertices (r s : Nat) : List (Point r s) :=
  (enum r).map Point.old ++ (enum s).map Point.mid ++ [.twin,.relayOne,.relayTwo]

theorem vertices_all (x : Point r s) : x∈vertices r s := by
  cases x <;> simp [vertices,List.mem_map,enum_mem]

theorem vertices_nd : (vertices r s).Nodup := by
  have a := map_nd (@Point.old r s) (fun e => Point.old.inj e) (enum_nodup r)
  have b := map_nd (@Point.mid r s) (fun e => Point.mid.inj e) (enum_nodup s)
  have c : ([Point.twin,Point.relayOne,Point.relayTwo] : List (Point r s)).Nodup := by simp
  unfold vertices
  apply append_nd (append_nd a b ?_) c
  · intro x xm y ym eq
    rcases List.mem_append.mp xm with l|m
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
      simp at ym
      rcases ym with rfl|rfl|rfl <;> cases eq
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      simp at ym
      rcases ym with rfl|rfl|rfl <;> cases eq
  · intro x xm y ym eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp xm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ym
    cases eq

theorem vertices_len : (vertices r s).length=r+s+3 := by simp [vertices,Nat.add_assoc]

def dirLeft (i : Fin s) : Point r s×Point r s := (.old (D.endpoints i).1,.mid i)
def dirRight (i : Fin s) : Point r s×Point r s := (.old (D.endpoints i).2,.mid i)

def leafCore : List (Point r s×Point r s) :=
  [(.old (D.endpoints (special D)).1,.twin),(.old (D.endpoints (special D)).2,.twin),
   (.relayOne,.mid (rootOne D)),(.relayTwo,.mid (special D))]

def edges : List (Point r s×Point r s) :=
  (enum s).map (dirLeft D) ++ (enum s).map (dirRight D) ++ leafCore D

theorem edges_length : (edges D).length=2*s+4 := by
  simp [edges,leafCore]; omega

theorem edges_nd : (edges D).Nodup := by
  have a := map_nd (dirLeft D) (fun e => Point.mid.inj (congrArg Prod.snd e)) (enum_nodup s)
  have b := map_nd (dirRight D) (fun e => Point.mid.inj (congrArg Prod.snd e)) (enum_nodup s)
  have c : (leafCore D).Nodup := by simp [leafCore,D.endsDiff]
  unfold edges
  apply append_nd (append_nd a b ?_) c
  · intro x xm y ym eq
    rcases List.mem_append.mp xm with l|m
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
      simp [leafCore] at ym
      rcases ym with rfl|rfl|rfl|rfl
      · cases congrArg Prod.snd eq
      · cases congrArg Prod.snd eq
      · cases congrArg Prod.fst eq
      · cases congrArg Prod.fst eq
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      simp [leafCore] at ym
      rcases ym with rfl|rfl|rfl|rfl
      · cases congrArg Prod.snd eq
      · cases congrArg Prod.snd eq
      · cases congrArg Prod.fst eq
      · cases congrArg Prod.fst eq
  · intro x xm y ym eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp xm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ym
    have ij : i=j := Point.mid.inj (congrArg Prod.snd eq)
    subst j
    exact D.endsDiff i (Point.old.inj (congrArg Prod.fst eq))

theorem edge_direction {x y : Point r s} (m : (x,y)∈edges D) : flag x=true ∧ flag y=false := by
  rcases List.mem_append.mp m with t|t
  · rcases List.mem_append.mp t with p|p
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp p
      have ex : Point.old (D.endpoints i).1=x := congrArg Prod.fst eq
      have ey : Point.mid i=y := congrArg Prod.snd eq
      subst x; subst y; exact ⟨rfl,rfl⟩
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp p
      have ex : Point.old (D.endpoints i).2=x := congrArg Prod.fst eq
      have ey : Point.mid i=y := congrArg Prod.snd eq
      subst x; subst y; exact ⟨rfl,rfl⟩
  · simp [leafCore] at t
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem edge_norev (x y : Point r s) (e : (x,y)∈edges D) : (y,x)∉edges D :=
  fun h => Bool.noConfusion ((edge_direction D e).1.symm.trans (edge_direction D h).2)

theorem edge_exact (x y : Point r s) :
    adj D x y ↔ (x,y)∈edges D ∨ (y,x)∈edges D := by
  cases x <;> cases y <;>
    simp [edges,dirLeft,dirRight,leafCore,List.mem_map,enum_mem,adj,on,eq_comm,or_assoc,or_left_comm,or_comm]

#print axioms edges_nd
#print axioms edge_exact
end LongCyclePartite.TwinTransfer