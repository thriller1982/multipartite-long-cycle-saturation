import SparseTypedSaturation

namespace LongCyclePartite

namespace SparseTyped
open EdgeLists
open OddHost (verts mem_verts)
open Alternating (enum enum_mem enum_nodup enum_length)
variable {L C k n : Nat} {I : Type} (D : Data L C k n I)

def coreVerts : List (Vertex k n) := D.vertices.map D.embed

@[simp] theorem core_mem {x : Vertex k n} : x ∈ coreVerts D ↔ ∃ z, D.embed z = x := by
  simp [coreVerts, List.mem_map, D.vertices_all]

theorem core_nd : (coreVerts D).Nodup := map_nd D.embed D.inj D.vertices_nodup

def leaves : List (Vertex k n) := (verts (k:=k) (n:=n)).filter (fun x => !(coreVerts D).contains x)

@[simp] theorem leaf_mem {x : Vertex k n} : x ∈ leaves D ↔ leaf D x := by
  have a : ((coreVerts D).contains x = false) ↔ x ∉ coreVerts D := by
    simp
  simp only [leaves,List.mem_filter,Bool.not_eq_true', mem_verts,true_and,a,core_mem]
  constructor
  · exact fun hn z e => hn ⟨z,e⟩
  · exact fun hn he => let ⟨z,e⟩ := he; hn z e

theorem leaf_length : (leaves D).length + C = k*n := by
  let v : List (Vertex k n) := verts
  let c := coreVerts D
  let f := v.filter (fun x => c.contains x)
  have vn : v.Nodup := prod_nd (enum_nodup _) (enum_nodup _)
  have fn : f.Nodup := vn.filter _
  have fmem {x : Vertex k n} : x ∈ f ↔ x ∈ c := by
    simp [f,mem_verts, v]
  have feq := Nat.le_antisymm (subLength fn (core_nd D) (fun e => fmem.mp e))
    (subLength (core_nd D) fn (fun e => fmem.mpr e))
  have split := (List.filter_append_perm (fun x => c.contains x) v).length_eq
  have cle : c.length = C := by simp [c,coreVerts,D.vertices_len]
  change (f ++ leaves D).length = v.length at split
  simp only [List.length_append,feq,cle] at split
  have vl : v.length = k*n := by simp [v,verts]
  omega

def coreEdges : List (Vertex k n × Vertex k n) :=
  D.edges.map fun (u,v) => (D.embed u,D.embed v)

def leafEdges : List (Vertex k n × Vertex k n) :=
  (leaves D).map fun x => (x,D.embed (root D x))

def edges : List (Vertex k n × Vertex k n) := coreEdges D ++ leafEdges D

theorem edge_mem {x y : Vertex k n} : (x,y) ∈ edges D ↔ dir D x y := by
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨⟨u,v⟩,mem,e⟩ := List.mem_map.mp hm
      exact Or.inl ⟨u,v,mem,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
    · obtain ⟨z,mem,e⟩ := List.mem_map.mp hm
      have ex : z = x := congrArg Prod.fst e
      subst z
      exact Or.inr ⟨(leaf_mem D).mp mem,(congrArg Prod.snd e).symm⟩
  · rintro (⟨u,v,mem,rfl,rfl⟩|⟨lf,rfl⟩)
    · exact List.mem_append_left _ (List.mem_map_of_mem _ mem)
    · exact List.mem_append_right _ (List.mem_map_of_mem _ ((leaf_mem D).mpr lf))

theorem edges_exact : ExactEdges (graph D) (edges D) := by
  refine ⟨?_,?_,?_⟩
  · refine append_nd ?_ ?_ ?_
    · apply map_nd
      · intro x y he
        exact Prod.ext (D.inj (congrArg Prod.fst he)) (D.inj (congrArg Prod.snd he))
      · exact D.edges_nodup
    · apply map_nd _ (fun he => congrArg Prod.fst he)
      exact (prod_nd (enum_nodup k) (enum_nodup n)).filter _
    · intro x hx y hy eq
      subst y
      obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hy
      exact ((leaf_mem D).mp hz) u
        (show D.embed u = z from (congrArg Prod.fst he).symm)
  · intro x y he rev
    rw [edge_mem] at he rev
    rcases he with ⟨u,v,mem,rfl,rfl⟩ | ⟨lf,rfl⟩
    · rcases rev with ⟨u',v',o,e,f⟩ | ⟨lf,_⟩
      · obtain rfl := D.inj e
        obtain rfl := D.inj f
        exact D.edges_norev _ _ mem o
      · exact lf v rfl
    · rcases rev with ⟨u,v,_,_,ex⟩ | ⟨lf',_⟩
      · exact lf v ex.symm
      · exact lf' (root D x) rfl
  · intro x y
    change dir D x y ∨ dir D y x ↔ _
    rw [edge_mem,edge_mem]

theorem counted : (edges D).length + C = k*n + D.edges.length := by
  have p := leaf_length D
  simp [edges,coreEdges,leafEdges]
  omega

theorem transfer :
    ∃ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n)),
      saturated G L ∧ ExactEdges G es ∧ es.length+C = k*n+D.edges.length :=
  ⟨graph D,edges D,transfer_saturated D,edges_exact D,counted D⟩

#print axioms edges_exact
#print axioms transfer

end SparseTyped
end LongCyclePartite