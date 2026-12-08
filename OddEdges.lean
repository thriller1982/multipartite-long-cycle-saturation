import OddSaturation

namespace LongCyclePartite
def ExactEdges {k n : Nat} (G : HostSubgraph k n)
    (es : List (Vertex k n × Vertex k n)) : Prop :=
  es.Nodup ∧ (∀ x y, (x,y) ∈ es → (y,x) ∉ es) ∧
  ∀ x y, G.adj x y ↔ (x,y) ∈ es ∨ (y,x) ∈ es

namespace EdgeLists
variable {A B : Type}

theorem map_nd (f : A → B) (inj : ∀ {a b}, f a = f b → a = b)
    {xs : List A} (nd : xs.Nodup) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun _ _ h e => h (inj e)) nd

theorem append_nd {xs ys : List A} (nx : xs.Nodup) (ny : ys.Nodup)
    (disj : ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) : (xs++ys).Nodup :=
  List.pairwise_append.mpr ⟨nx,ny,disj⟩

def prod (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

@[simp] theorem prod_mem {xs : List A} {ys : List B} {x : A} {y : B} :
    (x,y) ∈ prod xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [prod, Prod.mk.injEq, and_left_comm, and_comm, and_assoc]

@[simp] theorem prod_length (xs : List A) (ys : List B) :
    (prod xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    simp [prod] at ih
    simp [prod,ih,Nat.add_mul,Nat.add_comm]

theorem prod_nd {xs : List A} {ys : List B} (nx : xs.Nodup) (ny : ys.Nodup) :
    (prod xs ys).Nodup := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    have hx := List.nodup_cons.mp nx
    change ((ys.map fun y => (x,y)) ++ prod xs ys).Nodup
    refine append_nd (map_nd _ (fun e => congrArg Prod.snd e) ny) (ih hx.2) ?_
    intro a ha b hb eq
    subst b
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact hx.1 (prod_mem.mp hb).1

theorem subLength {V : Type} [BEq V] [LawfulBEq V]
    {p q : List V} (ndp : p.Nodup) (ndq : q.Nodup)
    (sub : ∀ {x}, x ∈ p → x ∈ q) : p.length ≤ q.length := by
  induction p generalizing q with
  | nil => simp
  | cons x p ih =>
    have xp := List.nodup_cons.mp ndp
    have xq : x ∈ q := sub (List.mem_cons_self _ _)
    have ss : ∀ {z}, z ∈ p → z ∈ q.erase x := by
      intro z hz
      have hh : z ≠ x := fun e => xp.1 (e ▸ hz)
      exact (ndq.mem_erase_iff).mpr ⟨hh, sub (List.mem_cons_of_mem _ hz)⟩
    have le := ih xp.2 (ndq.erase x) @ss
    simp only [List.length_erase_of_mem xq] at le
    cases q with
    | nil => cases xq
    | cons y q => simp only [List.length_cons] at le ⊢; omega
end EdgeLists

namespace OddHost
open EdgeLists
open Alternating (enum enum_mem enum_nodup enum_length)
variable {h k n : Nat} (P : Params h k n)

def verts : List (Vertex k n) := prod (enum k) (enum n)

theorem mem_verts (v : Vertex k n) : v ∈ verts (k:=k) (n:=n) := by
  cases v
  apply prod_mem.mpr
  exact ⟨enum_mem _,enum_mem _⟩

def coreVerts : List (Vertex k n) :=
  ((enum h).map fun a => embed P (.inl a)) ++
  ((enum (h+1)).map fun b => embed P (.inr b))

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

theorem leaf_length : (leaves P).length + (2*h+1) = k*n := by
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
  have cle : c.length = 2*h+1 := by simp [c,coreVerts]; omega
  change (f ++ leaves P).length = v.length at split
  simp only [List.length_append,feq,cle] at split
  have vl : v.length = k*n := by simp [v,verts]
  omega

def coreEdges : List (Vertex k n × Vertex k n) :=
  (prod (enum h) (enum (h+1))).map fun (a,b) => (embed P (.inl a),embed P (.inr b))

def leafEdges : List (Vertex k n × Vertex k n) :=
  (leaves P).map fun x => (x,embed P (root P x))

def edges : List (Vertex k n × Vertex k n) := coreEdges P ++ leafEdges P

theorem edge_mem {x y : Vertex k n} : (x,y) ∈ edges P ↔ dir P x y := by
  obtain ⟨i,j⟩ := x
  simp [edges,coreEdges,leafEdges,dir, Prod.mk.injEq,enum_mem,eq_comm]
  constructor
  · rintro (hc | ⟨a,b,lf,⟨rfl,rfl⟩,ey⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨lf,ey⟩
  · rintro (hc | ⟨lf,ey⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨i,j,lf,⟨rfl,rfl⟩,ey⟩

theorem edges_exact : ExactEdges (graph P) (edges P) := by
  refine ⟨?_,?_,?_⟩
  · change (coreEdges P ++ leafEdges P).Nodup
    refine append_nd ?_ ?_ ?_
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
  · intro x y he rev
    rw [edge_mem] at he rev
    rcases he with ⟨i,j,rfl,rfl⟩ | ⟨lf,rfl⟩
    · rcases rev with ⟨a,b,e,_⟩ | ⟨lf,_⟩
      · exact Sum.inl_ne_inr (embed_inj P e.symm)
      · exact lf (.inr j) rfl
    · rcases rev with ⟨a,b,_,ex⟩ | ⟨lf',_⟩
      · exact lf (.inr b) ex.symm
      · exact lf' (root P x) rfl
  · intro x y
    change dir P x y ∨ dir P y x ↔ _
    rw [edge_mem,edge_mem]

theorem counted : (edges P).length + (2*h+1) = k*n + h*(h+1) := by
  have p := leaf_length P
  simp [edges,coreEdges,leafEdges]
  omega

#print axioms edges_exact
#print axioms counted
end OddHost
end LongCyclePartite

