import FlowerMarkCoords

namespace LongCyclePartite.FlowerBase

inductive LocalMark where
  | point : Fin 4 → LocalMark
  | edge : Fin 6 → LocalMark

def localEnds {m j : Nat} (h : j+1<m) : LocalMark → List (Fin (4*m))
  | .point v => [cell j v.val (by omega) v.isLt]
  | .edge e =>
    let E := endpointMap (codeEdge j e.val (by omega) e.isLt)
    [E.1,E.2]

def localForbid {m j : Nat} (h : j+1<m) : LocalMark → List (Fin (4*m)×Fin (4*m))
  | .point _ => []
  | .edge e => [endpointMap (codeEdge j e.val (by omega) e.isLt)]

theorem local_all_bounds {m j : Nat} (h : j+1<m) (A : LocalMark) :
    ∀ x∈localEnds h A, j≤x.val/4 ∧ x.val/4≤j+1 := by
  intro x xm
  cases A with
  | point v =>
    simp [localEnds] at xm
    subst x
    simp
  | edge e =>
    have sp : e.val<3 ∨ 3≤e.val := by omega
    rcases sp with sp|sp
    · have a := local_spoke_coords (m:=m) (j:=j) (t:=e.val) (by omega) sp
      rcases (show x=(endpointMap (codeEdge j e.val (by omega) e.isLt)).1 ∨
          x=(endpointMap (codeEdge j e.val (by omega) e.isLt)).2 from by simpa [localEnds] using xm) with rfl|rfl
      · have d : _=j := congrArg Prod.fst a.1
        simp only [hostCoord] at d
        exact ⟨Nat.le_of_eq d.symm,by rw [d]; omega⟩
      · have d : _=j := congrArg Prod.fst a.2
        simp only [hostCoord] at d
        exact ⟨Nat.le_of_eq d.symm,by rw [d]; omega⟩
    · have a := local_wire_coords (m:=m) (j:=j) (t:=e.val) (by omega) h sp e.isLt
      rcases (show x=(endpointMap (codeEdge j e.val (by omega) e.isLt)).1 ∨
          x=(endpointMap (codeEdge j e.val (by omega) e.isLt)).2 from by simpa [localEnds] using xm) with rfl|rfl
      · have d : _=j := congrArg Prod.fst a.1
        simp only [hostCoord] at d
        exact ⟨Nat.le_of_eq d.symm,by rw [d]; omega⟩
      · have d : _=j+1 := congrArg Prod.fst a.2
        simp only [hostCoord] at d
        exact ⟨by rw [d]; omega,Nat.le_of_eq d⟩

private theorem shift_local_points {m j g : Nat}
    (side : g<j ∨ j+1≤g) :
    ∀ {x y : Nat} {w : Fin (4*m)}, hostCoord w.val=(j+x,y) → x≤1 →
      ∀ {z : Fin (4*(m+4))}, hostCoord z.val=(shiftColumn g j+x,y) → shiftPoint g w=z := by
  intro x y w c xlt z n
  have a : w.val/4=j+x := congrArg Prod.fst c
  have t : w.val%4=y := congrArg Prod.snd c
  have b : z.val/4=shiftColumn g j+x := congrArg Prod.fst n
  have u : z.val%4=y := congrArg Prod.snd n
  apply coordinates_ext
  · rw [shiftPoint_col,a,b]
    rcases side with s|s
    · have t : g<j+x := by omega
      simp [shiftColumn,s,t]
      omega
    · have t : ¬g<j+x := by omega
      have n : ¬g<j := by omega
      simp [shiftColumn,t,n]
  · rw [shiftPoint_tip,t,u]

theorem local_shift_last {m j g : Nat} (h : j+1<m) : shiftColumn g j+1<m+4 := by
  unfold shiftColumn
  split <;> omega

theorem shift_local_marks {m j g : Nat} (h : j+1<m) (side : g<j ∨ j+1≤g) (A : LocalMark) :
    (localEnds h A).map (shiftPoint g)=localEnds (local_shift_last h (g:=g)) A ∧
    mappedPairs (shiftPoint g) (localForbid h A)=localForbid (local_shift_last h (g:=g)) A := by
  cases A with
  | point v =>
    have f : shiftPoint g (cell j v.val (by omega : j<m) v.isLt)=
        cell (shiftColumn g j) v.val (by have := local_shift_last h (g:=g); omega) v.isLt := by
      apply shift_local_points side (x:=0) (y:=v.val)
      · exact Prod.ext (by simp [hostCoord]) (by simp [hostCoord])
      · omega
      · exact Prod.ext (by simp [hostCoord]) (by simp [hostCoord])
    exact ⟨by simp [localEnds,f],rfl⟩
  | edge e =>
    let J := shiftColumn g j
    have H := local_shift_last h (g:=g)
    let o := endpointMap (codeEdge j e.val (by omega : j<m) e.isLt)
    let n := endpointMap (codeEdge J e.val (by omega : J<m+4) e.isLt)
    have ends : shiftPoint g o.1=n.1 ∧ shiftPoint g o.2=n.2 := by
      by_cases sp : e.val<3
      · have a := local_spoke_coords (m:=m) (j:=j) (t:=e.val) (by omega) sp
        have b := local_spoke_coords (m:=m+4) (j:=J) (t:=e.val) (by omega) sp
        exact ⟨shift_local_points side (x:=0) (by simpa using a.1) (by decide) (by simpa using b.1),
          shift_local_points side (x:=0) (by simpa using a.2) (by decide) (by simpa using b.2)⟩
      · have a := local_wire_coords (m:=m) (j:=j) (t:=e.val) (by omega) h (by omega) e.isLt
        have b := local_wire_coords (m:=m+4) (j:=J) (t:=e.val) (by omega) H (by omega) e.isLt
        exact ⟨shift_local_points side (x:=0) (by simpa using a.1) (by decide) (by simpa using b.1),
          shift_local_points side (x:=1) a.2 (by decide) b.2⟩
    change ([o.1,o.2] : List (Fin (4*m))).map (shiftPoint g)=[n.1,n.2] ∧
      [(shiftPoint g o.1,shiftPoint g o.2)]=[n]
    simp [ends.1,ends.2]

#print axioms shift_local_marks
end LongCyclePartite.FlowerBase
