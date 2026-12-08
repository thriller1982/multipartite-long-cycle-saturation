import FlowerBaseBridge
import FlowerCertificateModel

namespace LongCyclePartite.FlowerBase
open LowerPath (EdgeEq)
open FlowerCertificates (adjacent markedEdge edgeKey)

def codeEdge {m : Nat} (j t : Nat) (hj : j<m) (ht : t<6) : Fin (6*m) :=
  ⟨6*j+t,by omega⟩
theorem code_column {m j t : Nat} (hj : j<m) (ht : t<6) :
    column (codeEdge j t hj ht)=j := by change (6*j+t)/6=j; omega
theorem code_kind {m j t : Nat} (hj : j<m) (ht : t<6) :
    kind (codeEdge j t hj ht)=t := by change (6*j+t)%6=t; omega

theorem marked_ends_exact {m : Nat} (i : Fin (6*m)) :
    edgeKey (endpointMap i).1.val (endpointMap i).2.val = markedEdge m (column i) (kind i) := by
  have K := kind_lt i
  have C := col_lt i
  change edgeKey (flatten (leftCoord i)) (flatten (rightCoord i)) = _
  by_cases h : kind i<3
  · have eq : 4*column i+(kind i+1)=4*column i+1+kind i := by omega
    simp [markedEdge,leftCoord,rightCoord,flatten,h,eq]
  · have z : kind i-2=1+(kind i-3) := by omega
    have zL : 4*column i+(kind i-2)=4*column i+1+(kind i-3) := by omega
    have zR : (if column i+1=m then swing (kind i-2) else kind i-2)=
        1+(if column i+1=m then (if kind i-3=0 then 0 else 3-(kind i-3)) else kind i-3) := by
      by_cases endJ : column i+1=m
      · by_cases t : kind i-2=1
        · have e : kind i-3=0 := by omega
          simp [endJ,swing,t,e]
        · have e : kind i-3≠0 := by omega
          simp [endJ,swing,t,e]
          omega
      · simp [endJ,z]
    simp [markedEdge,leftCoord,rightCoord,flatten,h,zL,zR,next_eq_mod C,Nat.add_assoc]

private theorem old_col_lt {m : Nat} (x : Fin (4*m)) : x.val/4 < m := by
  have h := x.isLt
  have q := Nat.mod_add_div x.val 4
  omega

private theorem eq_of_coords {m : Nat} {x y : Fin (4*m)}
    (h : x.val/4=y.val/4) (t : x.val%4=y.val%4) : x=y := by
  have p := Nat.mod_add_div x.val 4
  have q := Nat.mod_add_div y.val 4
  exact Fin.ext (by omega)

private theorem from_spoke {m : Nat} (hm : 5≤m)
    {x y : Fin (4*m)}
    (col : x.val/4=y.val/4) (tipX : x.val%4=0) (tipY : y.val%4≠0) :
    ∃ i : Fin (6*m), (endpointMap i).1=x ∧ (endpointMap i).2=y := by
  let j := x.val/4
  let t := y.val%4-1
  have tp : t<3 := by unfold t; omega
  let i := codeEdge j t (old_col_lt x) (by omega)
  have ic : column i=j := code_column _ _
  have it : kind i=t := code_kind _ _
  refine ⟨i,Fin.ext ?_,Fin.ext ?_⟩
  · change flatten (leftCoord i)=x.val
    simp [flatten,leftCoord,ic,it,tp,j,tipX]
    omega
  · change flatten (rightCoord i)=y.val
    simp [flatten,rightCoord,ic,it,tp,j,t,col]
    omega

private theorem from_wire {m : Nat} {x y : Fin (4*m)}
    (col : y.val/4=nextColumn m (x.val/4)) (tipX : x.val%4≠0)
    (tipY : y.val%4=(if x.val/4+1=m then swing (x.val%4) else x.val%4)) :
    ∃ i : Fin (6*m), (endpointMap i).1=x ∧ (endpointMap i).2=y := by
  let j := x.val/4
  let t := x.val%4+2
  have tp : t<6 := by unfold t; omega
  have np : ¬t<3 := by unfold t; omega
  let i := codeEdge j t (old_col_lt x) tp
  have ic : column i=j := code_column _ _
  have it : kind i=t := code_kind _ _
  refine ⟨i,Fin.ext ?_,Fin.ext ?_⟩
  · change flatten (leftCoord i)=x.val
    simp [flatten,leftCoord,ic,it,np,j,t]
    omega
  · change flatten (rightCoord i)=y.val
    simp [flatten,rightCoord,ic,it,np,j,t,←col,←tipY]
    omega

theorem adjacency_to_flower_edge {m : Nat} (hm : 5≤m) {x y : Fin (4*m)}
    (e : adjacent m x.val y.val=true) :
    ∃ i : Fin (6*m), EdgeEq x y (endpointMap i) := by
  let j := x.val/4; let k := y.val/4
  let a := x.val%4; let b := y.val%4
  by_cases same : j=k
  · have e' : (a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0) := by
      have same0 : x.val/4=y.val/4 := same
      simpa [adjacent,j,k,a,b,same0] using e
    rcases e' with ⟨az,bp⟩|⟨bz,ap⟩
    · obtain ⟨i,u,v⟩ := from_spoke hm same az bp
      exact ⟨i,Or.inl ⟨u.symm,v.symm⟩⟩
    · obtain ⟨i,u,v⟩ := from_spoke hm same.symm bz ap
      exact ⟨i,Or.inr ⟨v.symm,u.symm⟩⟩
  · have e' : a≠0 ∧ b≠0 ∧
        ((j+1=k ∧ a=b) ∨ (k+1=j ∧ a=b) ∨
          (j+1=m ∧ k=0 ∧ swing a=b) ∨ (k+1=m ∧ j=0 ∧ swing b=a)) := by
      have same0 : ¬x.val/4=y.val/4 := same
      simpa [adjacent,j,k,a,b,same0,swing,or_assoc,and_assoc] using e
    obtain ⟨ap,bp,h⟩ := e'
    have kn := old_col_lt y
    have jn := old_col_lt x
    rcases h with ⟨jk,ab⟩|⟨kj,ab⟩|⟨jm,k0,ab⟩|⟨km,j0,ab⟩
    · have h : j+1≠m := by omega
      obtain ⟨i,u,v⟩ := from_wire (x:=x) (y:=y) (by change k=nextColumn m j; simpa [nextColumn,h] using jk.symm)
        ap (by simpa [j,a,b,h] using ab.symm)
      exact ⟨i,Or.inl ⟨u.symm,v.symm⟩⟩
    · have h : k+1≠m := by omega
      obtain ⟨i,u,v⟩ := from_wire (x:=y) (y:=x) (by change j=nextColumn m k; simpa [nextColumn,h] using kj.symm)
        bp (by simpa [k,a,b,h] using ab)
      exact ⟨i,Or.inr ⟨v.symm,u.symm⟩⟩
    · obtain ⟨i,u,v⟩ := from_wire (x:=x) (y:=y) (by change k=nextColumn m j; simpa [nextColumn,jm] using k0)
        ap (by change b=(if j+1=m then swing a else a); simpa [jm] using ab.symm)
      exact ⟨i,Or.inl ⟨u.symm,v.symm⟩⟩
    · obtain ⟨i,u,v⟩ := from_wire (x:=y) (y:=x) (by change j=nextColumn m k; simpa [nextColumn,km] using j0)
        bp (by change a=(if k+1=m then swing b else b); simpa [km] using ab.symm)
      exact ⟨i,Or.inr ⟨v.symm,u.symm⟩⟩

#print axioms marked_ends_exact
#print axioms adjacency_to_flower_edge
end LongCyclePartite.FlowerBase