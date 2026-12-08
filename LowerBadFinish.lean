import LowerChargeList

namespace LongCyclePartite
namespace LowerPath

theorem bad_serial_six_vertices {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (large : 7≤ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {a b u z w v : Vertex k n}
    (distinct : ([a,b,u,z,w,v] : List (Vertex k n)).Nodup)
    (au : Induced G.adj A a u) (uz : Induced G.adj A u z)
    (zw : Induced G.adj A z w) (wv : Induced G.adj A w v) (vb : Induced G.adj A v b)
    (uv : Induced G.adj A u v)
    (dz : NeighborPair (Induced G.adj A) z u w)
    (dw : NeighborPair (Induced G.adj A) w z v)
    (boundary : ∀ {i j}, Induced G.adj A i j → i∈[a,b,u,z,w,v] → j∉[a,b,u,z,w,v] → i=a ∨ i=b)
    (aColor : a.1=v.1) : False := by
  let B := Induced G.adj A
  have sym : ∀ {x y}, B x y → B y x := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have cap : ∀ {x y}, A x → A y → longPath G.adj ell x y → longPath B ell x y :=
    fun x y => maximal_robust_captures G.symmetric bm x y
  have ne : a≠z ∧ a≠v ∧ u≠z ∧ u≠v := by
    have aNo := (List.nodup_cons.mp distinct).1
    have uNo := (List.nodup_cons.mp ((List.nodup_cons.mp ((List.nodup_cons.mp distinct).2)).2)).1
    exact ⟨fun h => aNo (by simp [h]),fun h => aNo (by simp [h]),
      fun h => uNo (by simp [h]),fun h => uNo (by simp [h])⟩
  have noUW : ¬G.adj u w := by
    intro e
    exact (dw.2 u ⟨G.symmetric e,zw.2.2,uz.2.1⟩).elim ne.2.2.1 ne.2.2.2
  have uColor := degree_two_pair_same_part_in sym (fun e => e.1) sat (by omega) uz zw noUW dz
    (cap uz.2.1 zw.2.2)
  have aw : a.1≠w.1 := fun e => G.partite uv.1 (uColor.trans (e.symm.trans aColor))
  have noAW : ¬G.adj a w := by
    intro e
    exact (dw.2 a ⟨G.symmetric e,zw.2.2,au.2.1⟩).elim ne.1 ne.2.1
  exact nested_ports_contradiction sym (fun e => e.1) sat large distinct au uz zw wv vb
    (fun e => boundary e) aw noAW (cap au.2.1 zw.2.2)

#print axioms bad_serial_six_vertices
end LowerPath
end LongCyclePartite