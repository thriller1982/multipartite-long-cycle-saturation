import FlowerGlobalMarks

namespace LongCyclePartite.FlowerBase

private theorem same_args {m : Nat} (hm : 5≤m) (odd : m%2=1) :
    goodShape true 0 (m-2) := by
  unfold goodShape shapeSize
  simp
  omega
private theorem distinct_args {m k : Nat} (odd : m%2=1)
    (lo : 2≤k) (hi : k+1<m) : goodShape false (k-2) (m-1-k) := by
  unfold goodShape shapeSize
  simp
  omega

private theorem same_resize {m : Nat} (hm : 5≤m) :
    shapeSize true 0 (m-2)=m := by simp [shapeSize]; omega
private theorem distinct_resize {m k : Nat} (lo : 2≤k) (hi : k+1<m) :
    shapeSize false (k-2) (m-1-k)=m := by simp [shapeSize]; omega
private theorem distinct_repos {k : Nat} (lo : 2≤k) : shapeCol false (k-2)=k := by simp [shapeCol]; omega

private theorem p_same_rotated {m h : Nat} (hm : 5≤m) (odd : m%2=1) (hh : h<m)
    {i j : Fin (6*m)} (ij : i≠j) (r₁ : turnedCol m h (column i)=1) (r₂ : turnedCol m h (column j)=1) :
    globalWitness (.edge i) (.edge j) 1 := by
  have jj : 1+1<m := by omega
  obtain ⟨e,el⟩ := turn_global_edge hh jj i r₁
  obtain ⟨f,fl⟩ := turn_global_edge hh jj j r₂
  have diff : e.val≠f.val := by
    intro eq
    have e₀ : e=f := Fin.ext eq
    subst f
    have same := el.forbidden.trans fl.forbidden.symm
    change [(turn h hh (endpointMap i).1,turn h hh (endpointMap i).2)]=
      [(turn h hh (endpointMap j).1,turn h hh (endpointMap j).2)] at same
    have one : (turn h hh (endpointMap i).1,turn h hh (endpointMap i).2)=
      (turn h hh (endpointMap j).1,turn h hh (endpointMap j).2) := by simpa using same
    exact ij (flower_no_multiple hm (Or.inl ⟨turn_inj hh (congrArg Prod.fst one),turn_inj hh (congrArg Prod.snd one)⟩))
  by_cases lt : e.val<f.val
  · have a := normalized_p true 0 (m-2) (same_args hm odd) e f (fun _ => lt)
    exact unturn_local_witness el fl (transport_local (same_resize hm) rfl a)
  · have a := normalized_p true 0 (m-2) (same_args hm odd) f e (fun _ => by omega)
    exact global_witness_swap (unturn_local_witness fl el (transport_local (same_resize hm) rfl a))

private theorem p_distinct_rotated {m h k : Nat} (hm : 5≤m) (odd : m%2=1) (hh : h<m)
    (lo : 2≤k) (hi : k+1<m)
    {i j : Fin (6*m)} (r₁ : turnedCol m h (column i)=1) (r₂ : turnedCol m h (column j)=k) :
    globalWitness (.edge i) (.edge j) 1 := by
  have jj : 1+1<m := by omega
  obtain ⟨e,el⟩ := turn_global_edge hh jj i r₁
  obtain ⟨f,fl⟩ := turn_global_edge hh hi j r₂
  have a := normalized_p false (k-2) (m-1-k) (distinct_args odd lo hi) e f (by simp)
  exact unturn_local_witness el fl (transport_local (distinct_resize lo hi) (distinct_repos lo) a)

theorem flower_p_global {m : Nat} (hm : 5≤m) (odd : m%2=1) {i j : Fin (6*m)} (ne : i≠j) :
    globalWitness (.edge i) (.edge j) 1 := by
  by_cases same : column i=column j
  · obtain ⟨h,hh,hi,hj⟩ := align_same_columns hm (col_lt i) same
    exact p_same_rotated hm odd hh ne hi hj
  · rcases align_two_columns hm (col_lt i) (col_lt j) same with
       ⟨h,k,hh,lo,hi,x,y⟩|⟨h,k,hh,lo,hi,x,y⟩
    · exact p_distinct_rotated hm odd hh lo hi x y
    · exact global_witness_swap (p_distinct_rotated hm odd hh lo hi x y)

def globalQmiss {m : Nat} (x : Fin (4*m)) (i : Fin (6*m)) : Nat :=
  if x∈globalEnds (.edge i) then 1 else 0

private theorem global_to_touch_miss {m h j k : Nat} {hh : h<m} {hj : j+1<m} {hk : k+1<m}
    {x : Fin (4*m)} {i : Fin (6*m)} {v : Fin 4} {e : Fin 6}
    (xN : InLocal hh hj (.point x) (.point v)) (iN : InLocal hh hk (.edge i) (.edge e)) :
    globalQmiss x i=(if touches j k v e then 1 else 0) := by
  have ge := global_points_incident xN iN
  unfold globalQmiss
  by_cases q : x∈globalEnds (.edge i)
  · rw [if_pos q,if_pos (ge.mp q)]
  · rw [if_neg q,if_neg (fun p => q (ge.mpr p))]

private theorem q_same_rotated {m h : Nat} (hm : 5≤m) (odd : m%2=1) (hh : h<m)
    {x : Fin (4*m)} {i : Fin (6*m)} (r₁ : turnedCol m h (x.val/4)=1) (r₂ : turnedCol m h (column i)=1) :
    globalWitness (.point x) (.edge i) (globalQmiss x i) := by
  have jj : 1+1<m := by omega
  obtain ⟨v,vl⟩ := turn_global_point hh jj x r₁
  obtain ⟨e,el⟩ := turn_global_edge hh jj i r₂
  have a := normalized_q 0 0 (m-2) (same_args hm odd) v e
  rw [global_to_touch_miss vl el]
  exact unturn_local_witness vl el (transport_local (same_resize hm) rfl a)

private theorem q_point_first {m h k : Nat} (hm : 5≤m) (odd : m%2=1) (hh : h<m)
    (lo : 2≤k) (hi : k+1<m)
    {x : Fin (4*m)} {i : Fin (6*m)} (r₁ : turnedCol m h (x.val/4)=1) (r₂ : turnedCol m h (column i)=k) :
    globalWitness (.point x) (.edge i) (globalQmiss x i) := by
  have jj : 1+1<m := by omega
  obtain ⟨v,vl⟩ := turn_global_point hh jj x r₁
  obtain ⟨e,el⟩ := turn_global_edge hh hi i r₂
  have a := normalized_q 1 (k-2) (m-1-k) (distinct_args odd lo hi) v e
  have rr := distinct_repos lo
  change 2+(k-2)=k at rr
  have nd : qMiss 1 v e (k-2)=globalQmiss x i := by
    rw [global_to_touch_miss vl el]
    unfold qMiss qVcol qEcol
    change (if touches 1 (2+(k-2)) v e then 1 else 0) = _
    let eq (z : Nat) : Nat := if touches 1 z v e then 1 else 0
    exact congrArg eq rr
  rw [nd] at a
  exact unturn_local_witness vl el (transport_local (distinct_resize lo hi) (distinct_repos lo) a)

private theorem q_edge_first {m h k : Nat} (hm : 5≤m) (odd : m%2=1) (hh : h<m)
    (lo : 2≤k) (hi : k+1<m)
    {x : Fin (4*m)} {i : Fin (6*m)} (r₁ : turnedCol m h (column i)=1) (r₂ : turnedCol m h (x.val/4)=k) :
    globalWitness (.point x) (.edge i) (globalQmiss x i) := by
  have jj : 1+1<m := by omega
  obtain ⟨v,vl⟩ := turn_global_point hh hi x r₂
  obtain ⟨e,el⟩ := turn_global_edge hh jj i r₁
  have a := normalized_q 2 (k-2) (m-1-k) (distinct_args odd lo hi) v e
  have rr := distinct_repos lo
  change 2+(k-2)=k at rr
  have nd : qMiss 2 v e (k-2)=globalQmiss x i := by
    rw [global_to_touch_miss vl el]
    unfold qMiss qVcol qEcol
    change (if touches (2+(k-2)) 1 v e then 1 else 0) = _
    let eq (z : Nat) : Nat := if touches z 1 v e then 1 else 0
    exact congrArg eq rr
  rw [nd] at a
  exact global_witness_swap (unturn_local_witness el vl (transport_local (distinct_resize lo hi) (distinct_repos lo) a))

theorem flower_q_global {m : Nat} (hm : 5≤m) (odd : m%2=1) (x : Fin (4*m)) (i : Fin (6*m)) :
    globalWitness (.point x) (.edge i) (globalQmiss x i) := by
  have xm : x.val/4<m := by have := x.isLt; omega
  by_cases same : x.val/4=column i
  · obtain ⟨h,hh,hx,hi⟩ := align_same_columns hm xm same
    exact q_same_rotated hm odd hh hx hi
  · rcases align_two_columns hm xm (col_lt i) same with
       ⟨h,k,hh,lo,hi,a,b⟩|⟨h,k,hh,lo,hi,a,b⟩
    · exact q_point_first hm odd hh lo hi a b
    · exact q_edge_first hm odd hh lo hi a b

#print axioms flower_p_global
#print axioms flower_q_global
end LongCyclePartite.FlowerBase
