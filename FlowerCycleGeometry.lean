import FlowerCycleRoster

namespace LongCyclePartite.FlowerBase.CycleCut

def previousCol (m j : Nat) : Nat := if j=0 then m-1 else j-1

theorem previous_lt {m j : Nat} (h : j<m) : previousCol m j<m := by
  unfold previousCol
  split <;> omega
theorem next_previous {m j : Nat} (h : j<m) : nextColumn m (previousCol m j)=j := by
  unfold previousCol nextColumn
  by_cases z : j=0 <;> simp [z] <;> (try split) <;> omega
theorem previous_next {m j : Nat} : previousCol m (nextColumn m j)=j := by
  unfold previousCol nextColumn
  by_cases z : j+1=m <;> simp [z] <;> omega

def seamLane (i : Lane) : Lane := crossSwap 1 2 i

theorem seamLane_invol (i : Lane) : seamLane (seamLane i)=i := crossSwap_invol _ _ _
theorem seamLane_read (i : Lane) : (seamLane i).val+1=twistTip (i.val+1) := by
  have v := i.isLt
  have e : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases e with e|e|e
  · have eq : i=0 := Fin.ext e
    subst i; decide
  · have eq : i=1 := Fin.ext e
    subst i; decide
  · have eq : i=2 := Fin.ext e
    subst i; decide

def nextLane (m j : Nat) (i : Lane) : Lane := if j+1=m then seamLane i else i
def prevLane (j : Nat) (i : Lane) : Lane := if j=0 then seamLane i else i

theorem prev_next_lane {m j : Nat} (i : Lane) :
    prevLane (nextColumn m j) (nextLane m j i)=i := by
  unfold prevLane nextColumn nextLane
  by_cases a : j+1=m <;> simp [a,seamLane_invol]

def center {m : Nat} (j : Nat) (h : j<m) : Fin (4*m) := cell j 0 h (by decide)
def tip {m : Nat} (j : Nat) (h : j<m) (i : Lane) : Fin (4*m) :=
  cell j (i.val+1) h (by have := i.isLt; omega)

@[simp] theorem center_col {m j : Nat} (hj : j<m) : (center j hj).val/4=j := cell_col _ _
@[simp] theorem center_tip {m j : Nat} (hj : j<m) : (center j hj).val%4=0 := cell_tip _ _
@[simp] theorem tip_col {m j : Nat} (hj : j<m) (i : Lane) : (tip j hj i).val/4=j := cell_col _ _
@[simp] theorem tip_tip {m j : Nat} (hj : j<m) (i : Lane) : (tip j hj i).val%4=i.val+1 := cell_tip _ _

theorem tip_neighbors {m j : Nat} (hm : 5≤m) (hj : j<m) (i : Lane) {y : Fin (4*m)}
    (a : modelAdj m (tip j hj i) y) :
    y∈[tip (previousCol m j) (previous_lt hj) (prevLane j i),
       tip (nextColumn m j) (next_bound hj) (nextLane m j i),center j hj] := by
  change FlowerCertificates.adjacent m _ _=true at a
  rw [adjacent_coordinate_iff] at a
  simp only [tip_col,tip_tip] at a
  have il := i.isLt
  rcases a with ⟨col,s⟩|⟨_,_,_,w⟩
  · have z : y.val%4=0 := by rcases s with ⟨h,_⟩|⟨h,_⟩ <;> omega
    have e : y=center j hj := coordinates_ext (by simpa using col.symm) (by simpa using z)
    simp [e]
  · have yl : y.val/4<m := by have := y.isLt; omega
    rcases w with ⟨col,t⟩|⟨col,t⟩|⟨col,z,t⟩|⟨col,z,t⟩
    · have h : ¬j+1=m := by omega
      have e : y=tip (nextColumn m j) (next_bound hj) (nextLane m j i) :=
        coordinates_ext (by rw [tip_col]; simpa [nextColumn,h] using col.symm) (by simp [nextLane,h,←t])
      simp [e]
    · have h : ¬j=0 := by omega
      have e : y=tip (previousCol m j) (previous_lt hj) (prevLane j i) :=
        coordinates_ext (by simp [previousCol,h]; omega) (by simp [prevLane,h,←t])
      simp [e]
    · have e : y=tip (nextColumn m j) (next_bound hj) (nextLane m j i) :=
        coordinates_ext (by simp [nextColumn,col,z])
          (by simp [nextLane,col,seamLane_read,←t,twistTip])
      simp [e]
    · have v0 : y.val%4≠0 := by
        intro q
        have r : swing 0=5 := by decide
        rw [q,r] at t
        omega
      have tv := Nat.mod_lt y.val (by decide : 0<4)
      have t' : y.val%4=twistTip (i.val+1) := by
        have same : twistTip (y.val%4)=i.val+1 := by simpa [twistTip,v0] using t
        exact (twist_twice tv).symm.trans (congrArg twistTip same)
      have e : y=tip (previousCol m j) (previous_lt hj) (prevLane j i) :=
        coordinates_ext (by simp [previousCol,z]; omega)
          (by simp [prevLane,z,seamLane_read,t'])
      simp [e]

theorem tip_roster_nodup {m j : Nat} (hm : 5≤m) (hj : j<m) (i : Lane) :
    ([tip (previousCol m j) (previous_lt hj) (prevLane j i),
       tip (nextColumn m j) (next_bound hj) (nextLane m j i),center j hj] :
        List (Fin (4*m))).Nodup := by
  simp [List.nodup_cons]
  repeat' constructor
  all_goals
    intro e
    have c := congrArg (fun x : Fin (4*m) => x.val/4) e
    simp only [tip_col,center_col] at c
    have hm0 : m≠1 := by omega
    by_cases zero : j=0 <;> by_cases endj : j+1=m <;>
      simp [previousCol,nextColumn,zero,endj,Ne.symm hm0] at c <;> omega

theorem center_roster_nodup {m j : Nat} (hj : j<m) :
    ([tip j hj 0,tip j hj 1,tip j hj 2] : List (Fin (4*m))).Nodup := by
  simp [List.nodup_cons]
  repeat' constructor
  all_goals
    intro e
    have c := congrArg (fun x : Fin (4*m) => x.val%4) e
    simp [tip_tip] at c

#print axioms tip_neighbors
end LongCyclePartite.FlowerBase.CycleCut
