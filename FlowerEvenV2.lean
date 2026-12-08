import FlowerEvenExact

namespace LongCyclePartite.FlowerBase

def v2Count (k n ell : Nat) : Nat :=
  let q := (ell-2)/2
  k*n-ell+1+q*q+2*(ell-1-2*q)*q

theorem flower_even_v2_normal {m n : Nat} (hm : 5≤m) (hn : 6*m-1≤n) :
    v2Count 3 n (8*m)=3*n+(4*m-1)*(4*m-1)-1 := by
  have q : (8*m-2)/2=4*m-1 := by omega
  have delta : 8*m-1-2*(4*m-1)=1 := by omega
  unfold v2Count
  simp only [q,delta]
  omega

theorem flower_even_v2_gap {m n : Nat} (hm : 5≤m) (odd : m%2=1) (hn : 6*m-1≤n) :
    ∃ G : HostSubgraph 3 n, saturated G (8*m) ∧
      LowerPath.edgeCount G=3*n+2*m+1 ∧ LowerPath.edgeCount G<v2Count 3 n (8*m) := by
  obtain ⟨G,sg,e⟩ := (flower_even_exact hm odd hn).1
  refine ⟨G,sg,e,?_⟩
  rw [e,flower_even_v2_normal hm hn]
  have h : 2*(4*m-1)≤(4*m-1)*(4*m-1) :=
    Nat.mul_le_mul_right (4*m-1) (by omega)
  omega

theorem flower40_v2_gap {n : Nat} (hn : 29≤n) :
    (∃ G : HostSubgraph 3 n, saturated G 40 ∧ LowerPath.edgeCount G=3*n+11) ∧
    v2Count 3 n 40=3*n+360 := by
  have h := flower_even_exact (m:=5) (n:=n) (by decide) (by decide) (by simpa using hn)
  refine ⟨h.1,?_⟩
  rw [show 40=8*5 by decide,flower_even_v2_normal (by decide) (by simpa using hn)]
  omega

#print axioms flower_even_v2_gap
#print axioms flower40_v2_gap
end LongCyclePartite.FlowerBase
