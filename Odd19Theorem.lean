import Odd19Rows0
import Odd19Rows1
import Odd19Rows2
import Odd19Rows3
import Odd19Rows4
import Odd19Host
import LowerExactCount
import OddTheorem

namespace LongCyclePartite.Odd19
open SparseFlex

theorem finite_path (x y : Fin 25) {k : Nat} (pos : 0<k) (bd : k≤need x y) : longPath adj k x y := by
  have xv := x.isLt
  have h : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 ∨ x.val=19 ∨ x.val=20 ∨ x.val=21 ∨ x.val=22 ∨ x.val=23 ∨ x.val=24 := by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24
  · have e : x=0 := Fin.ext h0
    subst x
    exact from_row row0_covers row0_shapes pos bd
  · have e : x=1 := Fin.ext h1
    subst x
    exact from_row row1_covers row1_shapes pos bd
  · have e : x=2 := Fin.ext h2
    subst x
    exact from_row row2_covers row2_shapes pos bd
  · have e : x=3 := Fin.ext h3
    subst x
    exact from_row row3_covers row3_shapes pos bd
  · have e : x=4 := Fin.ext h4
    subst x
    exact from_row row4_covers row4_shapes pos bd
  · have e : x=5 := Fin.ext h5
    subst x
    exact from_row row5_covers row5_shapes pos bd
  · have e : x=6 := Fin.ext h6
    subst x
    exact from_row row6_covers row6_shapes pos bd
  · have e : x=7 := Fin.ext h7
    subst x
    exact from_row row7_covers row7_shapes pos bd
  · have e : x=8 := Fin.ext h8
    subst x
    exact from_row row8_covers row8_shapes pos bd
  · have e : x=9 := Fin.ext h9
    subst x
    exact from_row row9_covers row9_shapes pos bd
  · have e : x=10 := Fin.ext h10
    subst x
    exact from_row row10_covers row10_shapes pos bd
  · have e : x=11 := Fin.ext h11
    subst x
    exact from_row row11_covers row11_shapes pos bd
  · have e : x=12 := Fin.ext h12
    subst x
    exact from_row row12_covers row12_shapes pos bd
  · have e : x=13 := Fin.ext h13
    subst x
    exact from_row row13_covers row13_shapes pos bd
  · have e : x=14 := Fin.ext h14
    subst x
    exact from_row row14_covers row14_shapes pos bd
  · have e : x=15 := Fin.ext h15
    subst x
    exact from_row row15_covers row15_shapes pos bd
  · have e : x=16 := Fin.ext h16
    subst x
    exact from_row row16_covers row16_shapes pos bd
  · have e : x=17 := Fin.ext h17
    subst x
    exact from_row row17_covers row17_shapes pos bd
  · have e : x=18 := Fin.ext h18
    subst x
    exact from_row row18_covers row18_shapes pos bd
  · have e : x=19 := Fin.ext h19
    subst x
    exact from_row row19_covers row19_shapes pos bd
  · have e : x=20 := Fin.ext h20
    subst x
    exact from_row row20_covers row20_shapes pos bd
  · have e : x=21 := Fin.ext h21
    subst x
    exact from_row row21_covers row21_shapes pos bd
  · have e : x=22 := Fin.ext h22
    subst x
    exact from_row row22_covers row22_shapes pos bd
  · have e : x=23 := Fin.ext h23
    subst x
    exact from_row row23_covers row23_shapes pos bd
  · have e : x=24 := Fin.ext h24
    subst x
    exact from_row row24_covers row24_shapes pos bd

theorem paths18 {a b : Fin 25} (ne : a≠b) (late : 10≤a.val ∨ 10≤b.val) : longPath adj 18 a b := by
  have distinct : a.val≠b.val := fun e => ne (Fin.ext e)
  by_cases lt : a.val<b.val
  · have hb : 10≤b.val := by omega
    apply finite_path a b (by decide)
    simp [need,lt,hb]
    split <;> decide
  · have gt : b.val<a.val := by omega
    have ha : 10≤a.val := by omega
    apply path_reverse symm
    apply finite_path b a (by decide)
    simp [need,gt,ha]
    split <;> decide

theorem paths19 {a b : Fin 25} (ne : a≠b) (late : 10≤a.val ∨ 10≤b.val)
    (miss : ¬adj a b) : longPath adj 19 a b := by
  have distinct : a.val≠b.val := fun e => ne (Fin.ext e)
  by_cases lt : a.val<b.val
  · have hb : 10≤b.val := by omega
    exact finite_path a b (by decide) (by simp [need,lt,hb,miss])
  · have gt : b.val<a.val := by omega
    have ha : 10≤a.val := by omega
    have rev : ¬adj b a := fun e => miss (symm e)
    exact path_reverse symm (finite_path b a (by decide) (by simp [need,gt,ha,rev]))

theorem core_norev (x y : Fin 25) (e : (x,y)∈coreEdges) : (y,x)∉coreEdges := by
  have all : coreEdges.all (fun e => !coreEdges.contains (e.2,e.1)) = true := by decide
  have h := List.all_eq_true.mp all _ e
  simpa using h

def datum {k n : Nat} (hk : 3≤k) (ub : k≤15) (hn : 10≤n) : Data 19 25 k n where
  size := by decide
  nonempty := by decide
  embed := embed hk hn
  inj := embed_injective
  adj := adj
  symm := symm
  partite := color_partite hk
  forbids := no_long
  missing x y cross no := by
    change color hk x≠color hk y at cross
    apply paths19 (fun e : x=y => cross (congrArg (color hk) e)) _ no
    apply Classical.byContradiction
    intro h
    have lx : x.val<10 := by omega
    have ly : y.val<10 := by omega
    exact cross (by simp [color,lx,ly])
  support := support hk ub
  leaf_path c v _ ne := paths18 ne (Or.inl (support_mid hk ub c))
  supports_path c d ne := path_weaken (by decide)
    (paths18 (fun e => ne (support_inj e)) (Or.inl (support_mid hk ub c)))
  support_inj := support_inj
  support_elsewhere := support_elsewhere hk ub
  edges := coreEdges
  edges_nodup := by decide
  edges_norev := core_norev
  edges_complete := complete

theorem petersen_odd19_exact {k n : Nat} (hk : 3≤k) (ub : k≤15) (hn : 10≤n) :
    (∃ G : HostSubgraph k n, saturated G 19 ∧ LowerPath.edgeCount G=k*n+5) ∧
      (∀ G : HostSubgraph k n, saturated G 19 → k*n+5≤LowerPath.edgeCount G) := by
  constructor
  · obtain ⟨G,es,sa,co,h⟩ := transfer (datum hk ub hn)
    have size : (datum hk ub hn).edges.length=30 := rfl
    rw [size,LowerPath.exact_edgeCount_unique co] at h
    exact ⟨G,sa,by omega⟩
  · intro G sa
    have mul : 3*10 ≤ k*n := Nat.mul_le_mul hk hn
    exact LowerPath.quarter_lower_edgeCount G sa (by decide) hk (by omega)

theorem petersen_odd19_v2_gap {k n : Nat} (hk : 3≤k) (ub : k≤15) (hn : 10≤n) :
    ∃ G : HostSubgraph k n, saturated G 19 ∧
      LowerPath.edgeCount G+73=claimed 19 k n ∧ LowerPath.edgeCount G<claimed 19 k n := by
  obtain ⟨⟨G,sa,equals⟩,_⟩ := petersen_odd19_exact hk ub hn
  have mul : 3*10 ≤ k*n := Nat.mul_le_mul hk hn
  have q : claimed 19 k n=k*n+78 := by
    change k*n-18+64+32=k*n+78
    omega
  refine ⟨G,sa,?_,?_⟩ <;> rw [equals,q] <;> omega

#print axioms petersen_odd19_exact
#print axioms petersen_odd19_v2_gap
end LongCyclePartite.Odd19