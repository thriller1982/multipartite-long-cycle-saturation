import LowerLabels
import LowerInterface

namespace LongCyclePartite
namespace LowerPath

noncomputable def highListOf {k n : Nat} (G : HostSubgraph k n)
    (A : Vertex k n → Prop) (vs : List (Vertex k n)) : List (Vertex k n) :=
  (insideList vs A).filter (blockHigh (Induced G.adj A))

theorem mem_low_list {k n : Nat} {G : HostSubgraph k n} {A : Vertex k n → Prop}
    {vs : List (Vertex k n)} {x : Vertex k n} :
    x∈lowList G A vs ↔ x∈vs ∧ A x ∧ LowAt (Induced G.adj A) x := by
  classical
  simp [lowList,inside_mem,and_assoc]

theorem mem_high_list {k n : Nat} {G : HostSubgraph k n} {A : Vertex k n → Prop}
    {vs : List (Vertex k n)} {x : Vertex k n} :
    x∈highListOf G A vs ↔ x∈vs ∧ A x ∧ ¬LowAt (Induced G.adj A) x := by
  classical
  simp [highListOf,inside_mem,blockHigh_iff,and_assoc]

theorem lower_actual_block_from_rank_budget {k n ell rank q b t m : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 16≤ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (large : ell≤(insideList vs A).length)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    (five : 5 ≤ (highListOf G A vs).length) (low : ∃ x, x∈lowList G A vs)
    (rankEq : rank=q+m) (hiEq : (highListOf G A vs).length=b+t)
    (hand : b+2≤2*q) (cost : (doubleEdges G A es).length+2*t≤4*m) :
    (ell+3)/4+1 ≤ rank := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  let Y := lowList G A vs
  classical
  let high := fun x => decide (A x) && blockHigh B x
  have high_true : ∀ x, high x → x∈X := by
    intro x h
    have ib : A x ∧ ¬LowAt B x := by simpa [high,blockHigh_iff] using h
    exact mem_high_list.mpr ⟨all x,ib.1,ib.2⟩
  have high_back : ∀ x∈X, high x := by
    intro x m
    obtain ⟨_,a,l⟩ := mem_high_list.mp m
    simp [high,blockHigh_iff,a,l]
  have ir : ∀ {x y}, G.adj x y → x≠y :=
    fun h e => G.partite h (congrArg Prod.fst e)
  have ofA : ∀ x, A x → x∈X ∨ x∈Y := by
    intro x h
    by_cases q : LowAt B x
    · exact Or.inr (mem_low_list.mpr ⟨all x,h,q⟩)
    · exact Or.inl (mem_high_list.mpr ⟨all x,h,q⟩)
  let cert : QuotientCertificate G A rank := {
    high := high, highList := X, lowList := Y
    highCover := high_true
    highSelected := high_back
    highNodup := (inside_nd vn _).filter _
    highInBlock := fun _ h => (mem_high_list.mp h).2.1
    lowInBlock := fun _ h => (mem_low_list.mp h).2.1
    fiveHigh := five
    lowExists := low
    lowDegree := by
      intro y ym
      obtain ⟨a,b,ea,eb,p⟩ := (mem_low_list.mp ym).2.2
      exact ⟨a,b,p⟩
    highDegree := by
      intro x xm
      have m := mem_high_list.mp xm
      rcases actual_block_degree_split bm.1 ir (inside_nd vn A)
        (fun _ hx => (inside_mem.mp hx).2) (by omega) m.2.1 with h|h
      · exact False.elim (m.2.2 h)
      obtain ⟨a,b,c,ea,eb,ec,ab,ac,bc⟩ := h
      exact ⟨a,b,c,ea,eb,ec,ab,ac,bc,ofA a ea.2.2,ofA b eb.2.2,ofA c ec.2.2⟩
    D := (doubleEdges G A es).length
    tag := doubleTag (doubleEdges G A es)
    determinate := doubleTag_unique_pair
    localCover := by
      intro x y e
      simpa [highBit,high,e.2.1,e.2.2] using doubleTag_cover_edge exactE e
    simpleRank := q
    branch := b
    serial := t
    parallel := m
    rankEq := rankEq
    highCount := hiEq
    handshake := hand
    charged := cost
  }
  exact lower_from_quotient sat bm cert

theorem quarter_lower_from_rank_charging {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (el : 16≤ell)
    (hk : 3≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (card : vs.length=k*n) (room : ell≤vs.length)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    (charge : ∀ A, MaximalRobust G.adj A → HasThree A → ell≤(insideList vs A).length →
      5 ≤ (highListOf G A vs).length → (∃ x, x∈lowList G A vs) →
      ∃ rank q b t m,
        rank+vs.length≤es.length+1 ∧ rank=q+m ∧ (highListOf G A vs).length=b+t ∧
        b+2≤2*q ∧ (doubleEdges G A es).length+2*t≤4*m) :
    k*n+(ell+3)/4≤es.length := by
  by_cases enough : k*n+(ell+3)/4≤es.length
  · exact enough
  · have tight : es.length+9 < vs.length+ell := by omega
    obtain ⟨A,bm,three,large⟩ := large_cyclic_block_exists G sat (by omega) hk hn vn all exactE room tight
    by_cases five : 5≤(highListOf G A vs).length
    · by_cases low : ∃ x, x∈lowList G A vs
      · obtain ⟨rank,q,b,t,m,bd,eq,cnt,hand,cost⟩ := charge A bm three large five low
        have h := lower_actual_block_from_rank_budget sat el bm vn all large exactE five low eq cnt hand cost
        omega
      · have d := large_block_dense_if_few_high_or_no_low G sat (by omega) hn el vn all exactE bm three large
          (Or.inr (fun x ha h => low ⟨x,mem_low_list.mpr ⟨all x,ha,h⟩⟩))
        omega
    · have h : ((insideList vs A).filter (blockHigh (Induced G.adj A))).length≤4 := by
        change ¬5≤((insideList vs A).filter (blockHigh (Induced G.adj A))).length at five
        omega
      have d := large_block_dense_if_few_high_or_no_low G sat (by omega) hn el vn all exactE bm three large
        (Or.inl h)
      omega

#print axioms lower_actual_block_from_rank_budget
#print axioms quarter_lower_from_rank_charging
end LowerPath
end LongCyclePartite