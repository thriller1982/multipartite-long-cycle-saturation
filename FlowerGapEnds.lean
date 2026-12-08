import FlowerGapGeometry

namespace LongCyclePartite.FlowerBase

def laneOf {m : Nat} (x : Fin (4*m)) : Fin 3 :=
  ⟨x.val%4-1,by omega⟩

def cutLeft {m gap : Nat} (hg : gap+1<m) (i : Fin 3) : Fin (4*m) :=
  ⟨4*gap+i.val+1,by have := i.isLt; omega⟩
def cutRight {m gap : Nat} (hg : gap+1<m) (i : Fin 3) : Fin (4*m) :=
  ⟨4*(gap+1)+i.val+1,by have := i.isLt; omega⟩

private theorem left_col_read {m gap : Nat} (hg : gap+1<m) (i : Fin 3) :
    (cutLeft hg i).val/4=gap := by
  change (4*gap+i.val+1)/4=gap
  have := i.isLt
  omega
private theorem right_col_read {m gap : Nat} (hg : gap+1<m) (i : Fin 3) :
    (cutRight hg i).val/4=gap+1 := by
  change (4*(gap+1)+i.val+1)/4=gap+1
  have := i.isLt
  omega
private theorem left_tip_read {m gap : Nat} (hg : gap+1<m) (i : Fin 3) :
    (cutLeft hg i).val%4=i.val+1 := by
  change (4*gap+i.val+1)%4=i.val+1
  have := i.isLt
  omega
private theorem right_tip_read {m gap : Nat} (hg : gap+1<m) (i : Fin 3) :
    (cutRight hg i).val%4=i.val+1 := by
  change (4*(gap+1)+i.val+1)%4=i.val+1
  have := i.isLt
  omega

theorem crossing_tips {m gap : Nat} (hm : 5≤m) (hg : gap+1<m)
    {x y : Fin (4*m)} (e : FlowerCertificates.adjacent m x.val y.val=true)
    (cross : crossAt gap x.val y.val) :
    x.val%4=y.val%4 ∧ x.val%4≠0 := by
  rw [adjacent_coordinate_iff] at e
  rcases e with ⟨same,_⟩|⟨_,x0,_,w⟩
  · rcases cross with ⟨g,h⟩|⟨g,h⟩ <;> omega
  · rcases w with ⟨a,b⟩|⟨a,b⟩|⟨a,b,_⟩|⟨a,b,_⟩
    · exact ⟨b,x0⟩
    · exact ⟨b,x0⟩
    · rcases cross with ⟨g,h⟩|⟨g,h⟩ <;> omega
    · rcases cross with ⟨g,h⟩|⟨g,h⟩ <;> omega

theorem crossing_lanes {m gap : Nat} (hm : 5≤m) (hg : gap+1<m)
    {x y : Fin (4*m)} (e : FlowerCertificates.adjacent m x.val y.val=true)
    (cross : crossAt gap x.val y.val) :
    (x=cutLeft hg (laneOf x) ∧ y=cutRight hg (laneOf x)) ∨
    (x=cutRight hg (laneOf x) ∧ y=cutLeft hg (laneOf x)) := by
  have h := crossing_tips hm hg e cross
  have xt : (laneOf x).val+1=x.val%4 := by unfold laneOf; change x.val%4-1+1=x.val%4; omega
  have xx := Nat.mod_add_div x.val 4
  have yy := Nat.mod_add_div y.val 4
  rcases cross with ⟨a,b⟩|⟨a,b⟩
  · apply Or.inl
    constructor
    · apply Fin.ext
      change x.val=4*gap+(laneOf x).val+1
      omega
    · apply Fin.ext
      change y.val=4*(gap+1)+(laneOf x).val+1
      omega
  · apply Or.inr
    constructor
    · apply Fin.ext
      change x.val=4*(gap+1)+(laneOf x).val+1
      omega
    · apply Fin.ext
      change y.val=4*gap+(laneOf x).val+1
      omega

theorem crossing_same_lane {m gap : Nat} (hm : 5≤m) (hg : gap+1<m)
    {x y u v : Fin (4*m)} (e : FlowerCertificates.adjacent m x.val y.val=true)
    (f : FlowerCertificates.adjacent m u.val v.val=true)
    (ex : crossAt gap x.val y.val) (fy : crossAt gap u.val v.val)
    (eq : laneOf x=laneOf u) : (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have p := crossing_lanes hm hg e ex
  have q := crossing_lanes hm hg f fy
  rw [←eq] at q
  rcases p with ⟨x₀,y₀⟩|⟨x₀,y₀⟩ <;> rcases q with ⟨u₀,v₀⟩|⟨u₀,v₀⟩
  · exact Or.inl ⟨x₀.trans u₀.symm,y₀.trans v₀.symm⟩
  · exact Or.inr ⟨x₀.trans v₀.symm,y₀.trans u₀.symm⟩
  · exact Or.inr ⟨x₀.trans v₀.symm,y₀.trans u₀.symm⟩
  · exact Or.inl ⟨x₀.trans u₀.symm,y₀.trans v₀.symm⟩

theorem gap_start_edge {m gap : Nat} (hg : gap+1<m) (i : Fin 3) :
    FlowerCertificates.adjacent (m+4) (shiftPoint gap (cutLeft hg i)).val
      (insertPoint gap hg (FlowerPump.tipAt 0 i)).val=true := by
  have v := i.isLt
  have p : (FlowerPump.tipAt 0 i).val=i.val+1 := by
    change 4*0+i.val+1=i.val+1
    omega
  apply adjacent_ordinary_wire
  · rw [shiftPoint_col,left_col_read,insertPoint_col,p]
    simp [shiftColumn]; omega
  · simp [shiftPoint_tip,left_tip_read]
  · rw [shiftPoint_tip,left_tip_read,insertPoint_tip,p]
    omega

theorem gap_end_edge {m gap : Nat} (hg : gap+1<m) (i : Fin 3) :
    FlowerCertificates.adjacent (m+4) (insertPoint gap hg (FlowerPump.tipAt 3 i)).val
      (shiftPoint gap (cutRight hg i)).val=true := by
  have v := i.isLt
  have p : (FlowerPump.tipAt 3 i).val=12+(i.val+1) := by
    change 4*3+i.val+1=12+(i.val+1)
    omega
  apply adjacent_ordinary_wire
  · rw [shiftPoint_col,right_col_read,insertPoint_col,p]
    have big : gap<gap+1 := by omega
    simp [shiftColumn,big]; omega
  · rw [insertPoint_tip,p]
    omega
  · rw [shiftPoint_tip,right_tip_read,insertPoint_tip,p]
    omega

#print axioms crossing_lanes
#print axioms gap_start_edge
#print axioms gap_end_edge
end LongCyclePartite.FlowerBase