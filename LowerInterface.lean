import LowerCross

namespace LongCyclePartite
namespace LowerPath

structure QuotientCertificate {k n : Nat} (G : HostSubgraph k n) (A : Vertex k n → Prop) (rank : Nat) where
  high : Vertex k n → Bool
  highList : List (Vertex k n)
  lowList : List (Vertex k n)
  highCover : ∀ x, high x → x∈highList
  highSelected : ∀ x∈highList, high x
  highNodup : highList.Nodup
  highInBlock : ∀ x∈highList, A x
  lowInBlock : ∀ x∈lowList, A x
  fiveHigh : 5 ≤ highList.length
  lowExists : ∃ x, x∈lowList
  lowDegree : ∀ y∈lowList, ∃ a b, NeighborPair (Induced G.adj A) y a b
  highDegree : ∀ x∈highList, ∃ a b c, Induced G.adj A x a ∧ Induced G.adj A x b ∧
    Induced G.adj A x c ∧ a≠b ∧ a≠c ∧ b≠c ∧ (a∈highList∨a∈lowList) ∧
      (b∈highList∨b∈lowList) ∧ (c∈highList∨c∈lowList)
  D : Nat
  tag : Vertex k n → Vertex k n → Option (Fin D)
  determinate : ∀ {a b x y j}, tag a b = some j → tag x y = some j → (a=x ∧ b=y) ∨ (a=y ∧ b=x)
  localCover : ∀ {x y}, Induced G.adj A x y → 1 ≤ highBit high x+highBit high y+labelBit tag x y
  simpleRank : Nat
  branch : Nat
  serial : Nat
  parallel : Nat
  rankEq : rank = simpleRank+parallel
  highCount : highList.length = branch+serial
  handshake : branch+2 ≤ 2*simpleRank
  charged : D+2*serial ≤ 4*parallel

theorem lower_from_quotient {k n ell rank : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell)
    {A : Vertex k n → Prop} (max : MaximalRobust G.adj A)
    (Q : QuotientCertificate G A rank) :
    (ell+3)/4+1 ≤ rank := by
  obtain ⟨x,xm,y,ym,ne,miss⟩ :=
    high_low_allowed_in_block Q.highInBlock Q.lowInBlock Q.highNodup Q.fiveHigh
      Q.lowExists Q.lowDegree Q.highDegree
  have p := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ ne miss)
  have p' := maximal_robust_captures G.symmetric max (Q.highInBlock _ xm) (Q.lowInBlock _ ym) p
  exact charge_from_route (tag:=Q.tag) (high:=Q.high) Q.determinate Q.localCover Q.highNodup Q.highCover
    (Q.highSelected _ xm) p' Q.rankEq Q.highCount Q.handshake Q.charged

theorem quarter_lower_from_large_block_certificates {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (large : 16 ≤ ell)
    (hk : 3≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (card : vs.length=k*n) (room : ell≤vs.length)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    (skeleton : ∀ A, MaximalRobust G.adj A → HasThree A → ell≤(insideList vs A).length →
      ((ell+3)/4+vs.length≤es.length) ∨
      ∃ rank, rank+vs.length≤es.length+1 ∧ Nonempty (QuotientCertificate G A rank)) :
    k*n+(ell+3)/4 ≤ es.length := by
  by_cases enough : k*n+(ell+3)/4 ≤ es.length
  · exact enough
  · have tight : es.length+9 < vs.length+ell := by omega
    obtain ⟨B,bm,bt,bs⟩ := large_cyclic_block_exists G sat (by omega) hk hn vn all exactE room tight
    rcases skeleton B bm bt bs with direct|⟨rank,budget,⟨Q⟩⟩
    · omega
    · have h := lower_from_quotient sat bm Q
      omega

#print axioms lower_from_quotient
#print axioms quarter_lower_from_large_block_certificates
end LowerPath
end LongCyclePartite