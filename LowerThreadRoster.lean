import LowerThreadCount

namespace LongCyclePartite
namespace LowerPath

theorem induced_edges_complete {k n : Nat} {G : HostSubgraph k n}
    {es : List (Vertex k n×Vertex k n)} (e : ExactEdges G es)
    (A : Vertex k n → Prop) (x y : Vertex k n) :
    Induced G.adj A x y ↔ (x,y)∈edgeInsideList es A ∨ (y,x)∈edgeInsideList es A := by
  constructor
  · intro h
    rcases (e.2.2 _ _).mp h.1 with f|f
    · exact Or.inl (edge_inside_mem.mpr ⟨f,h.2.1,h.2.2⟩)
    · exact Or.inr (edge_inside_mem.mpr ⟨f,h.2.2,h.2.1⟩)
  · rintro (f|f)
    · obtain ⟨fe,ha,hb⟩ := edge_inside_mem.mp f
      exact ⟨(e.2.2 _ _).mpr (Or.inl fe),ha,hb⟩
    · obtain ⟨fe,hb,ha⟩ := edge_inside_mem.mp f
      exact ⟨(e.2.2 _ _).mpr (Or.inr fe),ha,hb⟩

noncomputable def blockLowBit {k n : Nat} (G : HostSubgraph k n)
    (A : Vertex k n → Prop) (x : Vertex k n) : Bool := by
  classical
  exact decide (LowAt (Induced G.adj A) x)

theorem low_bit_true {k n : Nat} {G : HostSubgraph k n} {A : Vertex k n → Prop}
    {x : Vertex k n} :
    blockLowBit G A x=true ↔ LowAt (Induced G.adj A) x := by
  classical
  simp [blockLowBit]

theorem low_high_split_length {k n : Nat} {G : HostSubgraph k n}
    {A : Vertex k n → Prop} (vs : List (Vertex k n)) :
    (lowList G A vs).length+(highListOf G A vs).length=(insideList vs A).length := by
  classical
  have eq : (fun x => !(blockLowBit G A x)) = blockHigh (Induced G.adj A) := by
    funext x
    cases t : blockLowBit G A x with
    | false =>
      have nf : ¬ LowAt (Induced G.adj A) x := fun h =>
        Bool.noConfusion (t.symm.trans (low_bit_true.mpr h))
      simp [t,blockHigh_iff.mpr nf]
    | true =>
      have low := low_bit_true.mp t
      cases h : blockHigh (Induced G.adj A) x
      · simp [t,h]
      · exact False.elim ((blockHigh_iff.mp h) low)
  have f := (List.filter_append_perm (blockLowBit G A) (insideList vs A)).length_eq
  rw [List.length_append,eq] at f
  exact f

theorem actual_thread_roster_counts {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 5≤ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length)
    {es : List (Vertex k n×Vertex k n)} (exactE : ExactEdges G es) :
    ∃ (S : List (Vertex k n)),
      S = (lowList G A vs).filter (fun x => (neighborsIn (doubleEdges G A es) x).isEmpty) ∧
      (∀ y∈S, ∀ z, LowAt (Induced G.adj A) z → ¬Induced G.adj A y z) ∧
      (∀ y∈lowList G A vs,
        (∀ z, LowAt (Induced G.adj A) z → ¬Induced G.adj A y z) → y∈S) ∧
      (lowList G A vs).length=S.length+2*(doubleEdges G A es).length ∧
      (edgeInsideList es A).length + (highListOf G A vs).length =
        (edgeNeither (blockLowBit G A) (edgeInsideList es A)).length+S.length+
          (doubleEdges G A es).length+(insideList vs A).length := by
  classical
  let B := Induced G.adj A
  let I := insideList vs A
  let E := edgeInsideList es A
  let Y := lowList G A vs
  let f := blockLowBit G A
  have de : doubleEdges G A es = edgeBoth f E := by
    unfold doubleEdges edgeBoth
    congr 1
    funext e
    simp [f,blockLowBit]
  have en : E.Nodup := edge_inside_nd exactE.1 _
  have orE : ∀ a b, (a,b)∈E → (b,a)∉E :=
    fun a b ha hb => exactE.2.1 _ _ (edge_inside_mem.mp ha).1 (edge_inside_mem.mp hb).1
  have irr : ∀ e∈E, e.1≠e.2 := by
    intro e em
    obtain ⟨a,b⟩ := e
    intro eq
    have e' := (exactE.2.2 a b).mpr (Or.inl (edge_inside_mem.mp em).1)
    exact G.partite e' (congrArg Prod.fst eq)
  have yn : Y.Nodup := (inside_nd vn A).filter _
  have loc : ∀ x, f x → x∈Y := by
    intro x h
    have hh := low_bit_true.mp h
    obtain ⟨a,b,ea,_,_⟩ := (show LowAt B x from hh)
    exact mem_low_list.mpr ⟨all x,ea.2.1,hh⟩
  have sl : ∀ x∈Y, f x := fun x h => low_bit_true.mpr (mem_low_list.mp h).2.2
  have ld : ∀ x∈Y, LowAt B x := fun x h => low_bit_true.mp (sl x h)
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have uniq : ∀ {x y z}, x∈Y → y∈Y → z∈Y → B y x → B y z → x=z := by
    intro x y z hx hy hz ex ez
    apply Classical.byContradiction
    intro ne
    exact actual_block_no_three_lows sat el bm (inside_nd vn A)
      (fun q qm => (inside_mem.mp qm).2) size (sym ex) ez ne (ld x hx) (ld y hy) (ld z hz)
  obtain ⟨S,D,eqS,eqD,isol,isolBack,eqY,eqE⟩ := single_double_edges_count en orE irr
    (induced_edges_complete exactE A) yn f loc sl ld @sym @uniq
  rw [eqD,←de] at eqS eqY eqE
  refine ⟨S,eqS,?_,?_,eqY,?_⟩
  · intro y ym z l
    exact isol y ym z (loc z (low_bit_true.mpr l))
  · intro y ym b
    exact isolBack y ym (fun z zm => b z (ld z zm))
  · have total := low_high_split_length (G:=G) (A:=A) vs
    change Y.length+(highListOf G A vs).length=I.length at total
    change E.length+(highListOf G A vs).length =
      (edgeNeither f E).length+S.length+(doubleEdges G A es).length+I.length
    omega

#print axioms induced_edges_complete
#print axioms actual_thread_roster_counts
end LowerPath
end LongCyclePartite