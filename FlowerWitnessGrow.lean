import FlowerLocalMarks

namespace LongCyclePartite.FlowerBase

def localWitness {m j k : Nat} (hj : j+1<m) (hk : k+1<m) (A B : LocalMark) (miss : Nat) : Prop :=
  ∃ x∈localEnds hj A, ∃ y∈localEnds hk B,
    longPath (fun u v => modelAdj m u v ∧ avoidPairs (localForbid hj A++localForbid hk B) u v)
      (4*m-miss) x y

theorem witness_grow_between {m j k miss : Nat} (hm : 5≤m) (hj : j+1<m) (hk : k+1<m)
    (blank : j+5≤k) (one : miss≤1) (A B : LocalMark)
    (w : localWitness hj hk A B miss) :
    localWitness (m:=m+4) (j:=j) (k:=k+4) (by omega) (by omega) A B miss := by
  obtain ⟨x,xm,y,ym,p,pn,pc,ph,pt,pl⟩ := w
  have xc := local_all_bounds hj A x xm
  have yc := local_all_bounds hk B y ym
  obtain ⟨g,lo,hi,hg,new⟩ := extend_in_blank_run (j:=j+1) hm (by omega)
    pn pc ph pt (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  have left := shift_local_marks hj (g:=g) (Or.inr lo) A
  have right := shift_local_marks hk (g:=g) (Or.inl (by omega)) B
  have l₁ := left.1
  have l₂ := left.2
  have r₁ := right.1
  have r₂ := right.2
  simp only [shiftColumn,if_neg (by omega : ¬g<j)] at l₁ l₂
  simp only [shiftColumn,if_pos (by omega : g<k)] at r₁ r₂
  have a := List.mem_map_of_mem (shiftPoint g) xm
  have b := List.mem_map_of_mem (shiftPoint g) ym
  rw [l₁] at a
  rw [r₁] at b
  refine ⟨_,a,_,b,?_⟩
  unfold mappedPairs at l₂ r₂ new
  rw [List.map_append,l₂,r₂] at new
  obtain ⟨p,np,c,h,t,n⟩ := new
  exact ⟨p,np,c,h,t,by omega⟩

theorem witness_grow_tail {m j k miss : Nat} (hm : 5≤m) (hj : j+1<m) (hk : k+1<m)
    (jk : j≤k) (blank : k+5≤m) (one : miss≤1) (A B : LocalMark)
    (w : localWitness hj hk A B miss) :
    localWitness (m:=m+4) (j:=j) (k:=k) (by omega) (by omega) A B miss := by
  obtain ⟨x,xm,y,ym,p,pn,pc,ph,pt,pl⟩ := w
  have xc := local_all_bounds hj A x xm
  have yc := local_all_bounds hk B y ym
  obtain ⟨g,lo,hi,hg,new⟩ := extend_in_blank_run (j:=k+1) hm (by omega)
    pn pc ph pt (by omega) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  have left := shift_local_marks hj (g:=g) (Or.inr (by omega)) A
  have right := shift_local_marks hk (g:=g) (Or.inr lo) B
  have l₁ := left.1
  have l₂ := left.2
  have r₁ := right.1
  have r₂ := right.2
  simp only [shiftColumn,if_neg (by omega : ¬g<j)] at l₁ l₂
  simp only [shiftColumn,if_neg (by omega : ¬g<k)] at r₁ r₂
  have a := List.mem_map_of_mem (shiftPoint g) xm
  have b := List.mem_map_of_mem (shiftPoint g) ym
  rw [l₁] at a
  rw [r₁] at b
  refine ⟨_,a,_,b,?_⟩
  unfold mappedPairs at l₂ r₂ new
  rw [List.map_append,l₂,r₂] at new
  obtain ⟨p,np,c,h,t,n⟩ := new
  exact ⟨p,np,c,h,t,by omega⟩

#print axioms witness_grow_between
#print axioms witness_grow_tail
end LongCyclePartite.FlowerBase
