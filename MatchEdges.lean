import MatchSaturation

namespace LongCyclePartite

namespace MatchHost
open EdgeLists
open OddHost (verts mem_verts)
open MatchCore (Core Right)
open MatchPackets (key)
open Alternating (enum enum_mem enum_nodup enum_length)
variable {a t i k n : Nat} {P : Params a t i k n} (S : Placement P)

def coreVerts : List (Vertex k n) :=
  ((enum a).map fun a => embed P (.inl a)) ++
  ((rightList t i).map fun b => embed P (.inr b))

@[simp] theorem core_mem {x : Vertex k n} : x ∈ coreVerts (P:=P) ↔ ∃ z, embed P z = x := by
  simp only [coreVerts, List.mem_append, List.mem_map]
  constructor
  · intro hm
    rcases hm with ⟨a,_,he⟩|⟨b,_,he⟩
    · exact ⟨.inl a,he⟩
    · exact ⟨.inr b,he⟩
  · rintro ⟨a,rfl⟩
    cases a with
    | inl a => exact Or.inl ⟨a,enum_mem a,rfl⟩
    | inr b => exact Or.inr ⟨b,right_mem b,rfl⟩

theorem core_nd : (coreVerts (P:=P)).Nodup := by
  refine append_nd (map_nd _ (fun eq => Sum.inl.inj (embed_inj P eq)) (enum_nodup _))
    (map_nd _ (fun eq => Sum.inr.inj (embed_inj P eq)) right_nd) ?_
  intro a ha b hb eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr (embed_inj P eq)

def leaves : List (Vertex k n) := (verts (k:=k) (n:=n)).filter (fun x => !(coreVerts (P:=P)).contains x)

@[simp] theorem leaf_mem {x : Vertex k n} : x ∈ leaves (P:=P) ↔ leaf (P:=P) x := by
  have a : ((coreVerts (P:=P)).contains x = false) ↔ x ∉ coreVerts (P:=P) := by
    simp
  simp only [leaves,List.mem_filter,Bool.not_eq_true', mem_verts,true_and,a,core_mem]
  constructor
  · exact fun hn z e => hn ⟨z,e⟩
  · exact fun hn he => let ⟨z,e⟩ := he; hn z e

theorem leaf_length : (leaves (P:=P)).length + (ell a t i) = k*n := by
  let v : List (Vertex k n) := verts
  let c := coreVerts (P:=P)
  let f := v.filter (fun x => c.contains x)
  have vn : v.Nodup := prod_nd (enum_nodup _) (enum_nodup _)
  have fn : f.Nodup := vn.filter _
  have fmem {x : Vertex k n} : x ∈ f ↔ x ∈ c := by
    simp [f,mem_verts, v]
  have feq := Nat.le_antisymm (subLength fn (core_nd (P:=P)) (fun e => fmem.mp e))
    (subLength (core_nd (P:=P)) fn (fun e => fmem.mpr e))
  have split := (List.filter_append_perm (fun x => c.contains x) v).length_eq
  have cle : c.length = ell a t i := by simp [c,coreVerts,ell,Nat.add_assoc]
  change (f ++ leaves (P:=P)).length = v.length at split
  simp only [List.length_append,feq,cle] at split
  have vl : v.length = k*n := by simp [v,verts]
  omega

def coreEdges : List (Vertex k n × Vertex k n) :=
  (prod (enum a) (rightList t i)).map fun (a,b) => (embed P (.inl a),embed P (.inr b))

def leafEdges : List (Vertex k n × Vertex k n) :=
  (leaves (P:=P)).map fun x => (x,embed P (root S x))

def chordEdges : List (Vertex k n × Vertex k n) :=
  (enum t).map fun j => (embed P (.inr (bfalse j)),embed P (.inr (btrue j)))

def edges : List (Vertex k n × Vertex k n) :=
  coreEdges (P:=P) ++ leafEdges S ++ chordEdges (P:=P)

theorem edge_mem {x y : Vertex k n} : (x,y) ∈ edges S ↔ dir S x y := by
  obtain ⟨i,j⟩ := x
  simp [edges,coreEdges,leafEdges,chordEdges,dir, Prod.mk.injEq,enum_mem,right_mem,eq_comm]
  constructor
  · rintro (hc | ⟨a,b,lf,⟨rfl,rfl⟩,ey⟩ | hd)
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨lf,ey⟩)
    · exact Or.inr (Or.inr hd)
  · rintro (hc | ⟨lf,ey⟩ | hd)
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨i,j,lf,⟨rfl,rfl⟩,ey⟩)
    · exact Or.inr (Or.inr hd)

theorem edges_exact : ExactEdges (graph S) (edges S) := by
  refine ⟨?_,?_,?_⟩
  · unfold edges
    refine append_nd ?_ ?_ ?_
    · refine append_nd ?_ ?_ ?_
      · apply map_nd
        · intro a b eq
          exact Prod.ext (Sum.inl.inj (embed_inj P (congrArg Prod.fst eq)))
            (Sum.inr.inj (embed_inj P (congrArg Prod.snd eq)))
        · exact prod_nd (enum_nodup _) right_nd
      · apply map_nd _ (fun eq => congrArg Prod.fst eq)
        exact (prod_nd (enum_nodup k) (enum_nodup n)).filter _
      · intro a ha b hb eq
        subst b
        obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨x,hx,he⟩ := List.mem_map.mp hb
        exact ((leaf_mem (P:=P)).mp hx) (.inl i) (congrArg Prod.fst he).symm
    · apply map_nd
      · intro x y he
        exact congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (embed_inj P (show embed P (.inr (bfalse x)) = embed P (.inr (bfalse y)) from congrArg Prod.fst he))))
      · exact enum_nodup _
    · intro x hx y hy eq
      subst y
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with hc | hl
      · obtain ⟨⟨u,b⟩,_,he⟩ := List.mem_map.mp hc
        exact Sum.inl_ne_inr (embed_inj P
          (show embed P (.inl u) = embed P (.inr (bfalse j)) from congrArg Prod.fst he))
      · obtain ⟨v,hv,he⟩ := List.mem_map.mp hl
        exact ((leaf_mem (P:=P)).mp hv) (.inr (bfalse j))
          (show embed P (.inr (bfalse j)) = v from (congrArg Prod.fst he).symm)
  · intro x y he rev
    rw [edge_mem] at he rev
    rcases he with ⟨i,j,rfl,rfl⟩ | ⟨lf,rfl⟩ | ⟨j,rfl,rfl⟩
    · rcases rev with ⟨a,b,e,_⟩ | ⟨lf,_⟩ | ⟨j,_,e⟩
      · exact Sum.inl_ne_inr (embed_inj P e.symm)
      · exact lf (.inr j) rfl
      · exact Sum.inl_ne_inr (embed_inj P e)
    · rcases rev with ⟨a,b,_,ex⟩ | ⟨lf',_⟩ | ⟨j,_,e⟩
      · exact lf (.inr b) ex.symm
      · exact lf' (root S x) rfl
      · exact lf _ e.symm
    · rcases rev with ⟨a,b,e,_⟩ | ⟨lf,_⟩ | ⟨z,e,_⟩
      · exact Sum.inl_ne_inr (embed_inj P e.symm)
      · exact lf _ rfl
      · have d := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (embed_inj P e)))
        cases d
  · intro x y
    change dir S x y ∨ dir S y x ↔ _
    rw [edge_mem,edge_mem]

theorem counted : (edges S).length + (ell a t i) = k*n + a*(2*t+i) + t := by
  have p := leaf_length (P:=P)
  simp [edges,coreEdges,leafEdges,chordEdges]
  omega

#print axioms edges_exact
#print axioms counted
end MatchHost
end LongCyclePartite