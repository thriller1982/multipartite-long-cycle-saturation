import MatchEdges
namespace LongCyclePartite
namespace MatchHost

def aOf (L : Nat) := (L+1)/3
def tOf (L : Nat) := L-2*aOf L-1
def iOf (L : Nat) := 3*aOf L+2-L
def capacity (L : Nat) := 2*tOf L + (if iOf L=1 then 0 else iOf L)

theorem sizes {L : Nat} (h : 6 ≤ L) :
    2 ≤ aOf L ∧ 0 < tOf L ∧ 0 < iOf L ∧
    tOf L+iOf L = aOf L+1 ∧ ell (aOf L) (tOf L) (iOf L) = L := by
  unfold tOf iOf aOf ell
  omega

theorem matching_family (L k n : Nat) (hl : 6 ≤ L) (hk : 3 ≤ k)
    (hn : aOf L+1 ≤ n) (hc : k ≤ capacity L) :
    ∃ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n)),
      saturated G L ∧ ExactEdges G es ∧ es.length + 1 = k*n + aOf L*(L-aOf L-2) := by
  obtain ⟨ah,th,ih,bal,el⟩ := sizes hl
  let a := aOf L
  let t := tOf L
  let i := iOf L
  let P : Params a t i k n := ⟨hk,ah,th,ih,hn,bal,hc⟩
  obtain ⟨S⟩ := has_placement P
  refine ⟨graph S, edges S, ?_,edges_exact S,?_⟩
  · rw [← el]
    exact matching_saturated S
  · have c := counted S
    have d : 2*t+i = (L-a-2)+2 := by
      change ell a t i = L at el
      unfold ell at el
      have ht := P.ht
      have hi := P.hi
      omega
    change (edges S).length+ell a t i = k*n+a*(2*t+i)+t at c
    have el' : ell a t i = 2*a+t+1 := by unfold ell; have := P.bal; omega
    rw [el',d,Nat.mul_add] at c
    change (edges S).length+1 = k*n+a*(L-a-2)
    omega

theorem cap_even {h k : Nat} (hh : 4 ≤ h) (hk : k ≤ h+2) :
    k ≤ capacity (2*h+2) := by
  obtain ⟨ap,tp,ip,bal,el⟩ := sizes (L:=2*h+2) (by omega)
  unfold capacity
  by_cases iso : iOf (2*h+2)=1
  · simp only [iso, if_pos, Nat.add_zero]
    unfold ell at el
    have b : 3 ≤ aOf (2*h+2) := by unfold aOf; omega
    omega
  · rw [if_neg iso]
    have b : aOf (2*h+2) ≤ h-1 := by unfold aOf; omega
    unfold ell at el
    omega

theorem cap_odd {h k : Nat} (hh : 6 ≤ h) (hk : k ≤ h+1) :
    k ≤ capacity (2*h+1) := by
  obtain ⟨ap,tp,ip,bal,el⟩ := sizes (L:=2*h+1) (by omega)
  unfold capacity
  by_cases iso : iOf (2*h+1)=1
  · simp only [iso, if_pos, Nat.add_zero]
    unfold ell at el
    have b : 2 ≤ aOf (2*h+1) := by unfold aOf; omega
    omega
  · rw [if_neg iso]
    have b : aOf (2*h+1) ≤ h-2 := by unfold aOf; omega
    unfold ell at el
    omega

theorem even_gap {h a : Nat} (ha : a ≤ h) :
    a*((2*h+2)-a-2)+(h-a)*(h-a) = h*h := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  have chat : (2*(a+d)+2)-a-2 = a+2*d := by omega
  rw [chat,Nat.add_sub_cancel_left]
  rw [Nat.two_mul d]
  simp only [Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_comm d a]
  omega

theorem odd_gap {h a : Nat} (ha : a ≤ h) (hh : 1 ≤ h) :
    a*((2*h+1)-a-2)+(h-a)*(h-a-1)+h = h*h := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  by_cases zero : d=0
  · subst d
    simp only [Nat.add_zero,Nat.sub_self,Nat.zero_mul]
    have e : 2*a+1-a-2+1 = a := by omega
    have m := congrArg (a * ·) e
    simpa [Nat.mul_add] using m
  have chat : (2*(a+d)+1)-a-2 = a+d+(d-1) := by omega
  have dm : d-1+1=d := by omega
  rw [chat,Nat.add_sub_cancel_left]
  simp only [Nat.mul_add, Nat.add_mul]
  have mm := congrArg (a * ·) dm
  have dn := congrArg (d * ·) dm
  simp only [Nat.mul_add,Nat.mul_one] at mm dn
  rw [Nat.mul_comm d a]
  omega

theorem strict_even (h k n : Nat) (hh : 4 ≤ h) (hk : 3 ≤ k)
    (kc : k ≤ h+2) (hn : aOf (2*h+2)+1 ≤ n) :
    ∃ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n)),
      saturated G (2*h+2) ∧ ExactEdges G es ∧
      es.length + (h-aOf (2*h+2))*(h-aOf (2*h+2)) = EvenHost.v2Count h k n ∧
      es.length < EvenHost.v2Count h k n := by
  let a := aOf (2*h+2)
  obtain ⟨G,es,sat,ex,len⟩ := matching_family (2*h+2) k n (by omega) hk hn (cap_even hh kc)
  change es.length+1 = k*n + a*((2*h+2)-a-2) at len
  have al : a ≤ h-1 := by unfold a aOf; omega
  have gap := even_gap (a:=a) (h:=h) (by omega)
  have dp : 0 < (h-a)*(h-a) := Nat.mul_pos (by omega) (by omega)
  have kla := Nat.mul_le_mul hk hn
  have lb : 2*h+1 ≤ k*n := by
    change 3*(a+1) ≤ k*n at kla
    have ha : 2*h+3 < 3*(a+1) := by unfold a aOf; omega
    omega
  have rhs : EvenHost.v2Count h k n + 1 = k*n+h*h := by
    unfold EvenHost.v2Count
    omega
  refine ⟨G,es,sat,ex,?_,by omega⟩
  change es.length + (h-a)*(h-a) = EvenHost.v2Count h k n
  omega

theorem strict_odd_vs_old (h k n : Nat) (hh : 6 ≤ h) (hk : 3 ≤ k)
    (kc : k ≤ h+1) (hn : aOf (2*h+1)+1 ≤ n) :
    ∃ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n)),
      saturated G (2*h+1) ∧ ExactEdges G es ∧ es.length + h+1 < k*n+h*h := by
  let a := aOf (2*h+1)
  obtain ⟨G,es,sat,ex,len⟩ := matching_family (2*h+1) k n (by omega) hk hn (cap_odd hh kc)
  change es.length+1 = k*n + a*((2*h+1)-a-2) at len
  have al : a ≤ h-2 := by unfold a aOf; omega
  have gap := odd_gap (a:=a) (h:=h) (by omega) (by omega)
  have dp : 0 < (h-a)*(h-a-1) := Nat.mul_pos (by omega) (by omega)
  exact ⟨G,es,sat,ex,by omega⟩

theorem matching_core_hits_shorter {a t i : Nat} (ha : 2 ≤ a) (ht : 0 < t)
    (hi : 0 < i) (bal : t+i = a+1) :
    longCycle (MatchCore.R (a:=a) (t:=t) (i:=i)) (ell a t i-1) := by
  let j : Fin t := ⟨0,ht⟩
  let b : MatchCore.Right t i := bfalse j
  let z : MatchCore.Right t i := btrue j
  have eq : MatchPackets.key b = MatchPackets.key z := rfl
  have ne : b ≠ z := by
    intro e
    have d := congrArg Prod.snd (Sum.inl.inj e)
    cases d
  obtain ⟨l,nd,ch,hb,hz,len⟩ := MatchPackets.same_route (a:=a) bal hi eq ne
  exact ⟨l,.inr b,.inr z,nd,ch,hb,hz,MatchCore.symm (MatchPackets.chord_if_same eq ne),
    len,by omega⟩

theorem concrete_v2_ten {n : Nat} (hn : 4 ≤ n) :
    ∃ (G : HostSubgraph 3 n) (es : List (Vertex 3 n × Vertex 3 n)),
      saturated G 10 ∧ ExactEdges G es ∧ es.length = 3*n+14 := by
  obtain ⟨G,es,sat,ex,len⟩ := matching_family 10 3 n (by decide) (by decide)
    (by simpa [aOf]) (by decide)
  have he : aOf 10*(10-aOf 10-2) = 15 := by decide
  rw [he] at len
  exact ⟨G,es,sat,ex,by omega⟩

#print axioms matching_core_hits_shorter
#print axioms concrete_v2_ten
#print axioms matching_family
#print axioms strict_even
#print axioms strict_odd_vs_old
end MatchHost
end LongCyclePartite