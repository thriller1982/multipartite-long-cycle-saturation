import FlowerUnturn

namespace LongCyclePartite.FlowerBase

def alignBy (m j : Nat) : Nat := if j≤1 then 1-j else m+1-j

theorem alignBy_lt {m j : Nat} (hm : 5≤m) (jm : j<m) : alignBy m j<m := by
  unfold alignBy
  split <;> omega

theorem alignBy_self {m j : Nat} (hm : 5≤m) (jm : j<m) :
    turnedCol m (alignBy m j) j=1 := by
  unfold alignBy turnedCol
  split <;> split <;> omega

theorem alignBy_fwd {m j d : Nat} (jm : j<m) (dl : 1+d<m) :
    turnedCol m (alignBy m j) (j+d)=1+d := by
  unfold alignBy turnedCol
  split <;> split <;> omega

theorem alignBy_wrapped {m j k : Nat} (hm : 5≤m) (jm : j<m) (kj : k<j)
    (dl : 1+(m+k-j)<m) :
    turnedCol m (alignBy m j) k=1+(m+k-j) := by
  unfold alignBy turnedCol
  split <;> split <;> omega

theorem align_two_columns {m j k : Nat} (hm : 5≤m) (jm : j<m) (km : k<m) (ne : j≠k) :
    (∃ h d, h<m ∧ 2≤d ∧ d+1<m ∧ turnedCol m h j=1 ∧ turnedCol m h k=d) ∨
    (∃ h d, h<m ∧ 2≤d ∧ d+1<m ∧ turnedCol m h k=1 ∧ turnedCol m h j=d) := by
  have sort : ∀ {a b : Nat}, a<b → b<m →
      (∃ h d, h<m ∧ 2≤d ∧ d+1<m ∧ turnedCol m h a=1 ∧ turnedCol m h b=d) ∨
      (∃ h d, h<m ∧ 2≤d ∧ d+1<m ∧ turnedCol m h b=1 ∧ turnedCol m h a=d) := by
    intro a b ab bm
    by_cases small : b-a≤m-3
    · apply Or.inl
      have n : b=a+(b-a) := by omega
      refine ⟨alignBy m a,1+(b-a),alignBy_lt hm (by omega),by omega,by omega,alignBy_self hm (by omega),?_⟩
      conv => lhs; arg 3; rw [n]
      exact alignBy_fwd (by omega) (by omega)
    · apply Or.inr
      refine ⟨alignBy m b,1+(m+a-b),alignBy_lt hm bm,by omega,by omega,alignBy_self hm bm,?_⟩
      exact alignBy_wrapped hm bm ab (by omega)
  by_cases f : j<k
  · exact sort f km
  · exact (sort (a:=k) (b:=j) (by omega) jm).symm

theorem align_same_columns {m j k : Nat} (hm : 5≤m) (jm : j<m) (eq : j=k) :
    ∃ h, h<m ∧ turnedCol m h j=1 ∧ turnedCol m h k=1 := by
  subst k
  exact ⟨alignBy m j,alignBy_lt hm jm,alignBy_self hm jm,alignBy_self hm jm⟩

#print axioms align_two_columns
end LongCyclePartite.FlowerBase
