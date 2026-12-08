import OddSubdivisionHost
import FlowerEvenExact
import ResidueGapCycle

namespace LongCyclePartite.TwinTransfer.OddSubdivision

variable {r s : Nat} (D : Base r s)

structure Routes (t : Nat) : Prop where
  forbids : ¬ longCycle (oldAdj D) t
  mid_mid : ∀ i j, i≠j → ∃ x y, on D i x ∧ on D j y ∧
    longPath (omitTwo D i j) (t-1) x y
  near : ∀ i x, on D i x → ∃ y, on D i y ∧ longPath (omitOne D i) (t-1) x y
  far : ∀ i x, ¬ on D i x → ∃ y, on D i y ∧ longPath (omitOne D i) t x y

theorem Routes.ofPaths (p : Paths D) : Routes D r :=
  ⟨p.forbids, p.edge_edge, p.old_edge_near, p.old_edge_far⟩

theorem Routes.ofGapPaths (p : ResidueGap.GapPaths D) : Routes D (r-1) := by
  refine ⟨p.forbids, ?_, ?_, p.old_edge_far⟩
  · simpa only [Nat.sub_sub, Nat.one_add] using p.edge_edge
  · simpa only [Nat.sub_sub, Nat.one_add] using p.old_edge_near

private theorem mids {t : Nat} (P : Routes D t) {i j : Fin s} (ne : i≠j) :
    longPath (adj D) (2*t-1) (.inr i) (.inr j) := by
  obtain ⟨x,y,hx,hy,p⟩ := P.mid_mid i j ne
  exact path_weaken (by omega) (mid_mid D ne hx hy p)

private theorem far {t : Nat} (P : Routes D t) {i : Fin s} {x : Fin r} (no : ¬ on D i x) :
    longPath (adj D) (2*t) (.inl x) (.inr i) := by
  obtain ⟨y,hy,p⟩ := P.far i x no
  exact old_mid D hy p

private theorem old_any {t : Nat} (P : Routes D t) (i : Fin s) (x : Fin r) :
    longPath (adj D) (2*t-2) (.inl x) (.inr i) := by
  by_cases h : on D i x
  · obtain ⟨y,hy,p⟩ := P.near i x h
    exact path_weaken (by omega) (old_mid D hy p)
  · exact path_weaken (by omega) (far D P h)

private theorem missing {t k n : Nat} (P : Routes D t) (hk : 3≤k) (ho : r≤n) (hs : s≤2*n)
    (x y : Vertex r s) (co : (embed hk ho hs x).1 ≠ (embed hk ho hs y).1)
    (miss : ¬ adj D x y) : longPath (adj D) (2*t-1) x y := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact False.elim (co rfl)
    | inr i => exact path_weaken (by omega) (far D P miss)
  | inr i =>
    cases y with
    | inl a => exact path_reverse (symm D) (path_weaken (by omega) (far D P miss))
    | inr j => exact mids D P (fun e => co (by rw [e]))

def datum {t k n : Nat} (ht : 4≤t) (P : Routes D t) (hk : 3≤k) (ub : k≤s)
    (ho : r≤n) (hs : s≤2*n) : SparseTyped.Data (2*t-1) (r+s) k n (Vertex r s) where
  size := by omega
  base := .inl ⟨0, by have := D.fewOld; omega⟩
  vertices := vertices r s
  vertices_nodup := vertices_nd
  vertices_all := vertices_all
  vertices_len := by simp [vertices]
  embed := embed hk ho hs
  inj := embed_inj hk ho hs
  adj := adj D
  symm := symm D
  partite := by
    intro a b e
    have h := partite D hk e
    cases a <;> cases b <;> exact h
  forbids := no_long D ht P.forbids
  missing := missing D P hk ho hs
  support c := .inr (supportIndex hk ub c)
  leaf_path c v _ ne := by
    cases v with
    | inl x => exact path_weaken (by omega) (path_reverse (symm D) (old_any D P _ x))
    | inr j =>
      have ne' : supportIndex hk ub c ≠ j := fun e => ne (congrArg Sum.inr e)
      exact path_weaken (by omega) (mids D P ne')
  supports_path c d ne := by
    have ne' : supportIndex hk ub c ≠ supportIndex hk ub d :=
      fun e => ne (support_inj hk ub e)
    exact path_weaken (by omega) (mids D P ne')
  support_inj e := support_inj hk ub (Sum.inr.inj e)
  support_elsewhere := support_elsewhere (r:=r) hk ub
  edges := edges D
  edges_nodup := edges_nd D
  edges_norev := edges_norev D
  edges_complete := edges_complete D

theorem upper {t k n : Nat} (ht : 4≤t) (P : Routes D t) (hk : 3≤k) (ub : k≤s)
    (ho : r≤n) (hs : s≤2*n) :
    ∃ G : HostSubgraph k n, saturated G (2*t-1) ∧
      LowerPath.edgeCount G+(r+s)=k*n+2*s := by
  obtain ⟨G,es,sa,ee,c⟩ := SparseTyped.transfer (datum D ht P hk ub ho hs)
  change es.length+(r+s)=k*n+(edges D).length at c
  have size : (edges D).length=2*s := by simp [edges]; omega
  rw [size, LowerPath.exact_edgeCount_unique ee] at c
  exact ⟨G,sa,c⟩

theorem flower_odd_exact {m k n : Nat} (hm : 5≤m) (odd : m%2=1)
    (hk : 3≤k) (ub : k≤6*m) (hn : 4*m≤n) :
    (∃ G : HostSubgraph k n, saturated G (8*m-1) ∧ LowerPath.edgeCount G=k*n+2*m) ∧
    (∀ G : HostSubgraph k n, saturated G (8*m-1) → k*n+2*m≤LowerPath.edgeCount G) := by
  constructor
  · let D := FlowerBase.flowerBase hm
    have p : Routes D (4*m) := Routes.ofPaths D (FlowerBase.flower_all_path_properties hm odd)
    obtain ⟨G,sa,ec⟩ := upper D (by omega) p hk ub hn (by omega)
    have h : 2*(4*m)-1=8*m-1 := by omega
    rw [h] at sa
    exact ⟨G,sa,by omega⟩
  · intro G sa
    have room := Nat.mul_le_mul (show 3≤k from hk) hn
    have bound := LowerPath.quarter_lower_edgeCount G sa (by omega) hk (by omega)
    omega

#print axioms upper
#print axioms flower_odd_exact
end LongCyclePartite.TwinTransfer.OddSubdivision
