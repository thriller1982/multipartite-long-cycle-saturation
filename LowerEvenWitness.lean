import LowerEvenTight

namespace LongCyclePartite
namespace LowerPath

theorem actual_block_witness_budget {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (five : 5≤(highListOf G A vs).length) (low : ∃ t, t∈lowList G A vs) :
    ell≤2*(highListOf G A vs).length+(doubleEdges G A es).length := by
  classical
  let B := Induced G.adj A
  let X := highListOf G A vs
  let Y := lowList G A vs
  let xflag := fun x => decide (A x) && blockHigh B x
  have xn : X.Nodup := (inside_nd vn _).filter _
  have xall : ∀ x, xflag x → x∈X := by
    intro x h
    have m : A x ∧ ¬LowAt B x := by simpa [xflag,blockHigh_iff] using h
    exact mem_high_list.mpr ⟨all x,m.1,m.2⟩
  have xselect : ∀ x∈X, xflag x := by
    intro x m
    obtain ⟨_,ha,hi⟩ := mem_high_list.mp m
    simp [xflag,ha,blockHigh_iff,hi]
  have ofA : ∀ x, A x → x∈X ∨ x∈Y := by
    intro x a
    by_cases q : LowAt B x
    · exact Or.inr (mem_low_list.mpr ⟨all x,a,q⟩)
    · exact Or.inl (mem_high_list.mpr ⟨all x,a,q⟩)
  have ir : ∀ {x y}, G.adj x y → x≠y := fun e h => G.partite e (congrArg Prod.fst h)
  have hi : ∀ x∈X, ∃ a b c, B x a ∧ B x b ∧ B x c ∧
      a≠b ∧ a≠c ∧ b≠c ∧ (a∈X∨a∈Y) ∧ (b∈X∨b∈Y) ∧ (c∈X∨c∈Y) := by
    intro x xm
    have m := (mem_high_list.mp xm).2
    rcases actual_block_degree_split bm.1 ir (inside_nd vn A)
      (fun _ z => (inside_mem.mp z).2) (by omega) m.1 with h|h
    · exact False.elim (m.2 h)
    obtain ⟨a,b,c,xa,xb,xc,ab,ac,bc⟩ := h
    exact ⟨a,b,c,xa,xb,xc,ab,ac,bc,ofA a xa.2.2,ofA b xb.2.2,ofA c xc.2.2⟩
  have ya : ∀ y∈Y, A y := fun _ h => (mem_low_list.mp h).2.1
  have ld : ∀ y∈Y, ∃ a b, NeighborPair B y a b := by
    intro y ym
    obtain ⟨a,b,ea,eb,h⟩ := (mem_low_list.mp ym).2.2
    exact ⟨a,b,h⟩
  obtain ⟨x,xm,y,ym,ne,miss⟩ := high_low_allowed_in_block
    (fun _ h => (mem_high_list.mp h).2.1) ya xn five low ld hi
  have p := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ ne miss)
  have q := maximal_robust_captures G.symmetric bm (mem_high_list.mp xm).2.1 (ya y ym) p
  have tagging : ∀ {a b}, B a b → 1 ≤ highBit xflag a+highBit xflag b+
      labelBit (doubleTag (doubleEdges G A es)) a b := by
    intro a b e
    simpa [highBit,xflag,e.2.1,e.2.2] using doubleTag_cover_edge exactE e
  exact length_le_high_and_labels doubleTag_unique_pair @tagging xn xall (xselect x xm) q

#print axioms actual_block_witness_budget
end LowerPath
end LongCyclePartite