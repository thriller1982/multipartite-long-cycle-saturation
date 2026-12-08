import EvenSaturation

namespace LongCyclePartite

namespace EvenHost
open EdgeLists
open OddHost (verts mem_verts)
open OneChord (bzero bone zero_ne_one)
open Alternating (enum enum_mem enum_nodup enum_length)
variable {h k n : Nat} (P : Params h k n)

def coreVerts : List (Vertex k n) :=
  ((enum h).map fun a => embed P (.inl a)) ++
  ((enum (h+2)).map fun b => embed P (.inr b))

@[simp] theorem core_mem {x : Vertex k n} : x ∈ coreVerts P ↔ ∃ z, embed P z = x := by
  simp only [coreVerts, List.mem_append, List.mem_map]
  constructor
  · intro hm
    rcases hm with ⟨a,_,he⟩|⟨b,_,he⟩
    · exact ⟨.inl a,he⟩
    · exact ⟨.inr b,he⟩
  · rintro ⟨a,rfl⟩
    cases a with
    | inl a => exact Or.inl ⟨a,enum_mem a,rfl⟩
    | inr b => exact Or.inr ⟨b,enum_mem b,rfl⟩

theorem core_nd : (coreVerts P).Nodup := by
  refine append_nd (map_nd _ (fun eq => Sum.inl.inj (embed_inj P eq)) (enum_nodup _))
    (map_nd _ (fun eq => Sum.inr.inj (embed_inj P eq)) (enum_nodup _)) ?_
  intro a ha b hb eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr (embed_inj P eq)

def leaves : List (Vertex k n) := (verts (k:=k) (n:=n)).filter (fun x => !(coreVerts P).contains x)

@[simp] theorem leaf_mem {x : Vertex k n} : x ∈ leaves P ↔ leaf P x := by
  have a : ((coreVerts P).contains x = false) ↔ x ∉ coreVerts P := by
    simp
  simp only [leaves,List.mem_filter,Bool.not_eq_true', mem_verts,true_and,a,core_mem]
  constructor
  · exact fun hn z e => hn ⟨z,e⟩
  · exact fun hn he => let ⟨z,e⟩ := he; hn z e

theorem leaf_length : (leaves P).length + (2*h+2) = k*n := by
  let v : List (Vertex k n) := verts
  let c := coreVerts P
  let f := v.filter (fun x => c.contains x)
  have vn : v.Nodup := prod_nd (enum_nodup _) (enum_nodup _)
  have fn : f.Nodup := vn.filter _
  have fmem {x : Vertex k n} : x ∈ f ↔ x ∈ c := by
    simp [f,mem_verts, v]
  have feq := Nat.le_antisymm (subLength fn (core_nd P) (fun e => fmem.mp e))
    (subLength (core_nd P) fn (fun e => fmem.mpr e))
  have split := (List.filter_append_perm (fun x => c.contains x) v).length_eq
  have cle : c.length = 2*h+2 := by simp [c,coreVerts]; omega
  change (f ++ leaves P).length = v.length at split
  simp only [List.length_append,feq,cle] at split
  have vl : v.length = k*n := by simp [v,verts]
  omega

def coreEdges : List (Vertex k n × Vertex k n) :=
  (prod (enum h) (enum (h+2))).map fun (a,b) => (embed P (.inl a),embed P (.inr b))

def leafEdges : List (Vertex k n × Vertex k n) :=
  (leaves P).map fun x => (x,embed P (root P x))

def chordEdge : Vertex k n × Vertex k n :=
  (embed P (.inr (bzero h)),embed P (.inr (bone h)))

def edges : List (Vertex k n × Vertex k n) := coreEdges P ++ leafEdges P ++ [chordEdge P]

theorem edge_mem {x y : Vertex k n} : (x,y) ∈ edges P ↔ dir P x y := by
  obtain ⟨i,j⟩ := x
  simp [edges,coreEdges,leafEdges,chordEdge,dir, Prod.mk.injEq,enum_mem,eq_comm]
  constructor
  · rintro (hc | ⟨a,b,lf,⟨rfl,rfl⟩,ey⟩ | hd)
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨lf,ey⟩)
    · exact Or.inr (Or.inr hd)
  · rintro (hc | ⟨lf,ey⟩ | hd)
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨i,j,lf,⟨rfl,rfl⟩,ey⟩)
    · exact Or.inr (Or.inr hd)

theorem edges_exact : ExactEdges (graph P) (edges P) := by
  refine ⟨?_,?_,?_⟩
  · unfold edges
    refine append_nd ?_ (by simp) ?_
    · refine append_nd ?_ ?_ ?_
      · apply map_nd
        · intro a b eq
          exact Prod.ext (Sum.inl.inj (embed_inj P (congrArg Prod.fst eq)))
            (Sum.inr.inj (embed_inj P (congrArg Prod.snd eq)))
        · exact prod_nd (enum_nodup _) (enum_nodup _)
      · apply map_nd _ (fun eq => congrArg Prod.fst eq)
        exact (prod_nd (enum_nodup k) (enum_nodup n)).filter _
      · intro a ha b hb eq
        subst b
        obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨x,hx,he⟩ := List.mem_map.mp hb
        exact ((leaf_mem P).mp hx) (.inl i) (congrArg Prod.fst he).symm
    · intro a ha b hb eq
      have hb' : b = chordEdge P := by simpa using hb
      subst b
      subst a
      rcases List.mem_append.mp ha with hc | hl
      · obtain ⟨⟨i,j⟩,_,he⟩ := List.mem_map.mp hc
        exact Sum.inl_ne_inr (embed_inj P (show embed P (.inl i) = embed P (.inr (bzero h)) from congrArg Prod.fst he))
      · obtain ⟨x,hx,he⟩ := List.mem_map.mp hl
        exact ((leaf_mem P).mp hx) (.inr (bzero h)) (show embed P (.inr (bzero h)) = x from (congrArg Prod.fst he).symm)
  · intro x y he rev
    rw [edge_mem] at he rev
    rcases he with ⟨i,j,rfl,rfl⟩ | ⟨lf,rfl⟩ | ⟨rfl,rfl⟩
    · rcases rev with ⟨a,b,e,_⟩ | ⟨lf,_⟩ | ⟨_,e⟩
      · exact Sum.inl_ne_inr (embed_inj P e.symm)
      · exact lf (.inr j) rfl
      · exact Sum.inl_ne_inr (embed_inj P e)
    · rcases rev with ⟨a,b,_,ex⟩ | ⟨lf',_⟩ | ⟨_,e⟩
      · exact lf (.inr b) ex.symm
      · exact lf' (root P x) rfl
      · exact lf _ e.symm
    · rcases rev with ⟨a,b,e,_⟩ | ⟨lf,_⟩ | ⟨e,_⟩
      · exact Sum.inl_ne_inr (embed_inj P e.symm)
      · exact lf _ rfl
      · exact zero_ne_one h (Sum.inr.inj (embed_inj P e.symm))
  · intro x y
    change dir P x y ∨ dir P y x ↔ _
    rw [edge_mem,edge_mem]

theorem counted : (edges P).length + (2*h+2) = k*n + h*(h+2) + 1 := by
  have p := leaf_length P
  simp [edges,coreEdges,leafEdges]
  omega

def Nonleaf {k n : Nat} (G : HostSubgraph k n) (x : Vertex k n) : Prop :=
  ∃ y z, G.adj x y ∧ G.adj x z ∧ y ≠ z

theorem nonleaf_iff_core {x : Vertex k n} : Nonleaf (graph P) x ↔ x ∈ coreVerts P := by
  classical
  rw [core_mem]
  constructor
  · rintro ⟨y,z,ey,ez,ne⟩
    by_cases inC : ∃ c, embed P c = x
    · exact inC
    · have lf : leaf P x := fun v e => inC ⟨v,e⟩
      exact False.elim (ne ((leaf_unique P lf ey).trans (leaf_unique P lf ez).symm))
  · rintro ⟨a,rfl⟩
    cases a with
    | inl a =>
      refine ⟨embed P (.inr (bzero h)),embed P (.inr (bone h)),core_edge P (by trivial),
        core_edge P (by trivial),?_⟩
      exact fun e => zero_ne_one h (Sum.inr.inj (embed_inj P e))
    | inr b =>
      let a₀ : Fin h := ⟨0, by have := P.hp; omega⟩
      let a₁ : Fin h := ⟨1, by have := P.hp; omega⟩
      refine ⟨embed P (.inl a₀),embed P (.inl a₁),core_edge P (by trivial),
        core_edge P (by trivial),?_⟩
      intro e
      have v := congrArg Fin.val (Sum.inl.inj (embed_inj P e))
      change 0 = 1 at v
      omega

theorem core_length : (coreVerts P).length = 2*h+2 := by simp [coreVerts]; omega

#print axioms nonleaf_iff_core

#print axioms edges_exact
#print axioms counted
end EvenHost
end LongCyclePartite