import TwinRoster
import LowerExactCount

namespace LongCyclePartite.TwinTransfer
open SparseTyped

variable {r s : Nat} (D : Base r s)

def slot : Point r s → Nat
  | .old i => i.val
  | .mid i => if i=special D then 0 else i.val-1
  | .twin => 1
  | .relayOne => r
  | .relayTwo => r+1

def embed {n : Nat} (hOld : r+2≤n) (hMid : s-1≤n) (x : Point r s) : Vertex 3 n :=
  (color D x,⟨slot D x,by
    cases x with
    | old i => simp [slot]; have := i.isLt; omega
    | mid i =>
      change (if i=special D then 0 else i.val-1)<n
      by_cases h : i=special D
      · simp [h]; omega
      · simp [h]; have := i.isLt; omega
    | twin => simp [slot]; omega
    | relayOne => simp [slot]; omega
    | relayTwo => simp [slot]; omega⟩)

private def recover (c : Fin 3) (i : Nat) : Option (Point r s) :=
  if c=0 then
    if old : i<r then some (.old ⟨i,old⟩)
    else if i=r then some .relayOne else if i=r+1 then some .relayTwo else none
  else if c=1 then
    if mid : i+1<s then some (.mid ⟨i+1,mid⟩) else none
  else if i=0 then some (.mid (special D)) else if i=1 then some .twin else none

private theorem recover_code (x : Point r s) :
    recover D (color D x) (slot D x)=some x := by
  cases x with
  | old i => simp [recover,color,slot,i.isLt]
  | mid i =>
    by_cases h : i=special D
    · subst i; simp [recover,color,slot]
    · have ge : 0<i.val := by
        by_cases nz : i.val=0
        · exact False.elim (h (Fin.ext nz))
        · omega
      have sub : i.val-1+1=i.val := by omega
      simp [recover,color,slot,h,sub,i.isLt]
  | twin => simp [recover,color,slot]
  | relayOne => simp [recover,color,slot]
  | relayTwo => simp [recover,color,slot]

theorem embed_injective {n : Nat} {hOld : r+2≤n} {hMid : s-1≤n}
    {x y : Point r s} (eq : embed D hOld hMid x=embed D hOld hMid y) : x=y := by
  have a : color D x=color D y := congrArg Prod.fst eq
  have b : slot D x=slot D y := congrArg (fun z : Vertex 3 n => z.2.val) eq
  apply Option.some.inj
  rw [←recover_code D x,←recover_code D y,a,b]

def datum {n : Nat} (P : Paths D) (hOld : r+2≤n) (hMid : s-1≤n) :
    Data (2*r) (r+s+3) 3 n (Point r s) where
  size := by have := D.fewOld; omega
  base := .twin
  vertices := vertices r s
  vertices_nodup := vertices_nd
  vertices_all := vertices_all
  vertices_len := vertices_len
  embed := embed D hOld hMid
  inj := embed_injective D
  adj := adj D
  symm := adj_sym D
  partite := color_partite D
  forbids := core_no_long D P
  missing x y diff miss := all_missing D P diff miss
  support := supportPoint D
  leaf_path c v diff ne := all_leaf_paths D P c diff ne
  supports_path c d ne := all_support_paths D P ne
  support_inj := support_distinct D
  support_elsewhere := support_other_color D
  edges := edges D
  edges_nodup := edges_nd D
  edges_norev := edge_norev D
  edges_complete := edge_exact D

theorem twin_transfer_explicit {n : Nat} (P : Paths D) (hOld : r+2≤n) (hMid : s-1≤n) :
    ∃ G : HostSubgraph 3 n, saturated G (2*r) ∧
      LowerPath.edgeCount G+(r+s+3)=3*n+(2*s+4) := by
  obtain ⟨G,es,sa,e,count⟩ := transfer (datum D P hOld hMid)
  have size := edges_length D
  change es.length+(r+s+3)=3*n+(edges D).length at count
  rw [size,LowerPath.exact_edgeCount_unique e] at count
  exact ⟨G,sa,count⟩

theorem exact_even_from_base {m n : Nat} (C : Base (2*m) (3*m)) (P : Paths C)
    (hOld : 2*m+2≤n) (hMid : 3*m-1≤n) :
    (∃ G : HostSubgraph 3 n, saturated G (4*m) ∧ LowerPath.edgeCount G=3*n+m+1) ∧
    (∀ G : HostSubgraph 3 n, saturated G (4*m) → 3*n+m+1≤LowerPath.edgeCount G) := by
  have hm : 4≤m := by have h := C.fewOld; omega
  constructor
  · obtain ⟨G,h,e⟩ := twin_transfer_explicit C P hOld hMid
    have e4 : 2*(2*m)=4*m := by omega
    rw [e4] at h
    exact ⟨G,h,by omega⟩
  · intro G sa
    exact LowerPath.even_excess_edgeCount G sa (by decide) hm (by omega)

#print axioms twin_transfer_explicit
#print axioms exact_even_from_base
end LongCyclePartite.TwinTransfer