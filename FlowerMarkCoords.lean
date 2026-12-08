import FlowerAlign

namespace LongCyclePartite.FlowerBase

theorem end_left_coords {m : Nat} (i : Fin (6*m)) :
    hostCoord (endpointMap i).1.val=leftCoord i := by
  have k := kind_lt i
  have lt : (leftCoord i).2<4 := by unfold leftCoord; dsimp; split <;> omega
  change hostCoord (flatten (leftCoord i))=leftCoord i
  exact Prod.ext (col_read lt) (tip_read lt)

theorem end_right_coords {m : Nat} (i : Fin (6*m)) :
    hostCoord (endpointMap i).2.val=rightCoord i := by
  have k := kind_lt i
  have lt : (rightCoord i).2<4 := by
    unfold rightCoord
    split
    · dsimp; omega
    · dsimp; split
      · unfold swing; split <;> omega
      · omega
  change hostCoord (flatten (rightCoord i))=rightCoord i
  exact Prod.ext (col_read lt) (tip_read lt)

theorem turn_outgoing {m h j : Nat} (hh : h<m) (jh : j<m) (new : turnedCol m h j+1<m)
    {t : Nat} (nt : t≠0) :
    let k := nextColumn m j
    let u := if j+1=m then swing t else t
    turnedCol m h k=turnedCol m h j+1 ∧ turnedTip m h k u=turnedTip m h j t := by
  by_cases old : j+1=m
  · have nz : 0<h := by
      by_cases z : h=0
      · subst h
        have no : ¬m≤j := by omega
        simp [turnedCol,no,old] at new
      · omega
    have jwr : m≤j+h := by omega
    have n : ¬m≤h := by omega
    constructor
    · simp [nextColumn,turnedCol,old,n,jwr]; omega
    · simp [nextColumn,turnedTip,old,n,jwr,twistTip,nt]
  · have k : j+1<m := by omega
    by_cases jwr : m≤j+h <;> by_cases kwr : m≤j+1+h
    · constructor <;> simp [nextColumn,turnedCol,turnedTip,old,jwr,kwr] <;> omega
    · omega
    · simp [turnedCol,jwr] at new; omega
    · constructor <;> simp [nextColumn,turnedCol,turnedTip,old,jwr,kwr] <;> omega

theorem local_spoke_coords {m j t : Nat} (jm : j<m) (lt : t<3) :
    let i := codeEdge j t jm (by omega)
    hostCoord (endpointMap i).1.val=(j,0) ∧ hostCoord (endpointMap i).2.val=(j,t+1) := by
  simp [end_left_coords,end_right_coords,leftCoord,rightCoord,code_column,code_kind,lt]

theorem local_wire_coords {m j t : Nat} (jm : j<m) (jnext : j+1<m) (tmin : 3≤t) (lt : t<6) :
    let i := codeEdge j t jm lt
    hostCoord (endpointMap i).1.val=(j,t-2) ∧ hostCoord (endpointMap i).2.val=(j+1,t-2) := by
  have e : ¬t<3 := by omega
  have hl : j+1≠m := by omega
  simp [end_left_coords,end_right_coords,leftCoord,rightCoord,code_column,code_kind,e,nextColumn,hl]

theorem turn_edge_to_local {m h : Nat} (hh : h<m) (i : Fin (6*m)) {j : Nat}
    (jv : turnedCol m h (column i)=j) (jm : j+1<m) :
    ∃ t : Fin 6, let ni := codeEdge j t.val (by omega) t.isLt
      turn h hh (endpointMap i).1=(endpointMap ni).1 ∧
      turn h hh (endpointMap i).2=(endpointMap ni).2 := by
  have k := kind_lt i
  have c := col_lt i
  by_cases sp : kind i<3
  · let t := turnedTip m h (column i) (kind i+1)
    have tlt : t<4 := turned_tip_bound (by omega)
    have tp : t≠0 := by
      intro z
      have f := (turned_tip_zero (m:=m) (h:=h) (j:=column i) (t:=kind i+1) (by omega)).mp z
      omega
    let typ : Fin 6 := ⟨t-1,by omega⟩
    have l := local_spoke_coords (m:=m) (j:=j) (t:=typ.val) (by omega) (by change t-1<3; omega)
    have lc := end_left_coords i
    have rc := end_right_coords i
    simp [leftCoord,rightCoord,sp] at lc rc
    have a1 := congrArg Prod.fst lc
    have a2 := congrArg Prod.snd lc
    have b1 := congrArg Prod.fst rc
    have b2 := congrArg Prod.snd rc
    change (endpointMap i).1.val/4=column i at a1
    change (endpointMap i).1.val%4=0 at a2
    change (endpointMap i).2.val/4=column i at b1
    change (endpointMap i).2.val%4=kind i+1 at b2
    refine ⟨typ,coordinates_ext ?_ ?_,coordinates_ext ?_ ?_⟩
    · rw [turn_col,a1,jv]
      exact (congrArg Prod.fst l.1).symm
    · rw [turn_tip,a2,(turned_tip_zero (by decide : 0<4)).mpr rfl]
      exact (congrArg Prod.snd l.1).symm
    · rw [turn_col,b1,jv]
      exact (congrArg Prod.fst l.2).symm
    · rw [turn_tip,b1,b2]
      have e : typ.val+1=t := by change t-1+1=t; omega
      exact e.symm.trans (congrArg Prod.snd l.2).symm
  · let t := turnedTip m h (column i) (kind i-2)
    have tlt : t<4 := turned_tip_bound (by omega)
    have tp : t≠0 := by
      intro z
      have f := (turned_tip_zero (m:=m) (h:=h) (j:=column i) (t:=kind i-2) (by omega)).mp z
      omega
    let typ : Fin 6 := ⟨t+2,by omega⟩
    have l := local_wire_coords (m:=m) (j:=j) (t:=typ.val) (by omega) jm (by change 3≤t+2; omega) typ.isLt
    have lc := end_left_coords i
    have rc := end_right_coords i
    simp [leftCoord,rightCoord,sp] at lc rc
    have a1 := congrArg Prod.fst lc
    have a2 := congrArg Prod.snd lc
    have b1 := congrArg Prod.fst rc
    have b2 := congrArg Prod.snd rc
    change (endpointMap i).1.val/4=column i at a1
    change (endpointMap i).1.val%4=kind i-2 at a2
    change (endpointMap i).2.val/4=nextColumn m (column i) at b1
    change (endpointMap i).2.val%4=(if column i+1=m then swing (kind i-2) else kind i-2) at b2
    have q := turn_outgoing hh c (by rw [jv]; exact jm) (t:=kind i-2) (by omega)
    have e : typ.val-2=t := by change t+2-2=t; omega
    refine ⟨typ,coordinates_ext ?_ ?_,coordinates_ext ?_ ?_⟩
    · rw [turn_col,a1,jv]
      exact (congrArg Prod.fst l.1).symm
    · rw [turn_tip,a1,a2]
      exact e.symm.trans (congrArg Prod.snd l.1).symm
    · rw [turn_col,b1,q.1,jv]
      exact (congrArg Prod.fst l.2).symm
    · rw [turn_tip,b1,b2,q.2]
      exact e.symm.trans (congrArg Prod.snd l.2).symm

#print axioms turn_edge_to_local
end LongCyclePartite.FlowerBase
