import Twin20Rows0
import Twin20Rows1
import Twin20Rows2
import Twin20Rows3
import Twin20Rows4
import Twin20Rows5
import Twin20Rows6
import Twin20NoLong

namespace LongCyclePartite.Twin20
open SparseFlex

theorem finite_path (x y : Fin 28) {k : Nat} (pos : 0<k) (bd : k≤need x y) : longPath adj k x y := by
  have xv := x.isLt
  have h : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 ∨ x.val=19 ∨ x.val=20 ∨ x.val=21 ∨ x.val=22 ∨ x.val=23 ∨ x.val=24 ∨ x.val=25 ∨ x.val=26 ∨ x.val=27 := by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27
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
  · have e : x=25 := Fin.ext h25
    subst x
    exact from_row row25_covers row25_shapes pos bd
  · have e : x=26 := Fin.ext h26
    subst x
    exact from_row row26_covers row26_shapes pos bd
  · have e : x=27 := Fin.ext h27
    subst x
    exact from_row row27_covers row27_shapes pos bd

theorem core_partite {x y : Fin 28} (e : adj x y) : color x≠color y := by
  have all : coreEdges.all (fun e => decide (color e.1≠color e.2)) = true := by decide
  rcases (complete x y).mp e with e|e
  · exact of_decide_eq_true (List.all_eq_true.mp all _ e)
  · exact (of_decide_eq_true (List.all_eq_true.mp all _ e)).symm

theorem core_norev (x y : Fin 28) (e : (x,y)∈coreEdges) : (y,x)∉coreEdges := by
  have all : coreEdges.all (fun e => !coreEdges.contains (e.2,e.1)) = true := by decide
  have h := List.all_eq_true.mp all _ e
  simpa using h

def datum {n : Nat} (hn : 14≤n) : Data 20 28 3 n where
  size := by decide
  nonempty := by decide
  embed := embed hn
  inj := em_inj
  adj := adj
  symm := symm
  partite := core_partite
  forbids := no_long
  missing x y cross no := finite_path x y (by decide) (need_missing cross no)
  support := support
  leaf_path c v cross ne := finite_path (support c) v (by decide) (need_leaf c cross ne)
  supports_path c d ne := finite_path (support c) (support d) (by decide) (need_support ne)
  support_inj := support_inj
  support_elsewhere := support_elsewhere
  edges := coreEdges
  edges_nodup := by decide
  edges_norev := core_norev
  edges_complete := complete

theorem petersen_twin_upper {n : Nat} (hn : 14≤n) :
    ∃ (G : HostSubgraph 3 n) (es : List (Vertex 3 n×Vertex 3 n)),
      saturated G 20 ∧ ExactEdges G es ∧ es.length=3*n+6 := by
  obtain ⟨G,es,sat,co,h⟩ := transfer (datum hn)
  have size : (datum hn).edges.length=34 := rfl
  rw [size] at h
  exact ⟨G,es,sat,co,by omega⟩

#print axioms finite_path
#print axioms petersen_twin_upper
end LongCyclePartite.Twin20