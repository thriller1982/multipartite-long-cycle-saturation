import FlowerCycleGeometry

namespace LongCyclePartite.FlowerBase.CycleCut

def wireIn {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (j : Fin m) (i : Lane) : Bool :=
  uses E (tip j.val j.isLt i) (tip (previousCol m j.val) (previous_lt j.isLt) (prevLane j.val i))
def wireOut {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (j : Fin m) (i : Lane) : Bool :=
  uses E (tip j.val j.isLt i) (tip (nextColumn m j.val) (next_bound j.isLt) (nextLane m j.val i))
def spokeUse {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (j : Fin m) (i : Lane) : Bool :=
  uses E (tip j.val j.isLt i) (center j.val j.isLt)

def nextJ {m : Nat} (j : Fin m) : Fin m := ⟨nextColumn m j.val,next_bound j.isLt⟩
def countThree (f : Lane→Bool) : Nat := bit (f 0)+bit (f 1)+bit (f 2)

theorem count_three_twist (f : Lane→Bool) : countThree (fun i => f (seamLane i))=countThree f := by
  change bit (f 0)+bit (f 2)+bit (f 1)=bit (f 0)+bit (f 1)+bit (f 2)
  omega

theorem wire_link {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (j : Fin m) (i : Lane) :
    wireIn E (nextJ j) (nextLane m j.val i)=wireOut E j i := by
  unfold wireIn wireOut
  have p : previousCol m (nextJ j).val=j.val := previous_next
  have l : prevLane (nextJ j).val (nextLane m j.val i)=i := prev_next_lane i
  have eq : tip (previousCol m (nextJ j).val) (previous_lt (nextJ j).isLt)
      (prevLane (nextJ j).val (nextLane m j.val i))=tip j.val j.isLt i := by
    exact coordinates_ext (by rw [tip_col,tip_col]; exact p) (by simp [l])
  rw [eq,uses_symm]
  rfl

theorem outgoing_eq_next_incoming {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (j : Fin m) :
    countThree (wireOut E j)=countThree (wireIn E (nextJ j)) := by
  have f : wireOut E j=(fun i => wireIn E (nextJ j) (nextLane m j.val i)) := by
    funext i
    exact (wire_link E j i).symm
  rw [f]
  unfold nextLane
  by_cases z : j.val+1=m
  · simpa only [if_pos z] using count_three_twist (wireIn E (nextJ j))
  · simp [z]

structure CycleSelection {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) : Prop where
  ed : E.Nodup
  oriented : ∀ x y, (x,y)∈E → (y,x)∉E
  known : ∀ x y, uses E x y=true → modelAdj m x y
  deg : ∀ x, LowerPath.degreeAt E x=2

theorem selection_of_word {m : Nat} (hm : 5≤m) {p : List (Fin (4*m))} {a b : Fin (4*m)}
    (nd : p.Nodup) (c : chain (modelAdj m) p) (e : modelAdj m b a)
    (h : p.head?=some a) (t : p.getLast?=some b) (lo : 4*m≤p.length) :
    CycleSelection (edges p a b) := by
  exact ⟨edges_nodup nd t,edges_oriented nd (by omega) h t,fun _ _ => used_is_model c e,
    fun x => cycle_edge_degree nd h t (covers_all nd lo x)⟩

theorem spokes_two {m : Nat} {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (j : Fin m) :
    countThree (spokeUse E j)=2 := by
  have d := degree_roster C.ed C.oriented (center_roster_nodup j.isLt)
    (fun y yy => FlowerBase.center_roster j.isLt (C.known (center j.val j.isLt) y yy))
  have dd := C.deg (center j.val j.isLt)
  unfold countThree spokeUse
  have wa (i : Lane) : uses E (tip j.val j.isLt i) (center j.val j.isLt)=
      uses E (center j.val j.isLt) (tip j.val j.isLt i) := uses_symm _ _ _
  rw [wa 0,wa 1,wa 2]
  rw [filter_three] at d
  exact d.symm.trans dd

theorem tip_two {m : Nat} (hm : 5≤m) {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E)
    (j : Fin m) (i : Lane) :
    bit (wireIn E j i)+bit (wireOut E j i)+bit (spokeUse E j i)=2 := by
  have d := degree_roster C.ed C.oriented (tip_roster_nodup hm j.isLt i)
    (fun y yy => tip_neighbors hm j.isLt i (C.known (tip j.val j.isLt i) y yy))
  rw [filter_three] at d
  exact d.symm.trans (C.deg (tip j.val j.isLt i))

theorem face_sum {m : Nat} (hm : 5≤m) {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (j : Fin m) :
    countThree (wireIn E j)+countThree (wireIn E (nextJ j))=4 := by
  rw [←outgoing_eq_next_incoming]
  have sp := spokes_two C j
  have l0 := tip_two hm C j 0
  have l1 := tip_two hm C j 1
  have l2 := tip_two hm C j 2
  unfold countThree at *
  omega

theorem all_two_wires {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (j : Fin m) :
    countThree (wireIn E j)=2 ∧ countThree (wireOut E j)=2 := by
  let z : Fin m := ⟨0,by omega⟩
  let F (i : Nat) := if p : i<m then countThree (wireIn E ⟨i,p⟩) else countThree (wireIn E z)
  have last : ¬m<m := by omega
  have zLt : 0<m := by omega
  have close : F m=F 0 := by simp [F,last,zLt,z]
  have step : ∀ i<m, F i+F (i+1)=4 := by
    intro i im
    have d := face_sum hm C ⟨i,im⟩
    have f : F (i+1)=countThree (wireIn E (nextJ ⟨i,im⟩)) := by
      by_cases last : i+1=m
      · have zer : nextJ (⟨i,im⟩ : Fin m)=z := Fin.ext (by change nextColumn m i=0; simp [nextColumn,last])
        rw [zer]
        simp [F,last]
      · have ini : i+1<m := by omega
        have eq : nextJ (⟨i,im⟩ : Fin m)=⟨i+1,ini⟩ :=
          Fin.ext (by change nextColumn m i=i+1; simp [nextColumn,last])
        rw [eq]
        simp [F,ini]
    rw [f]
    change (if p : i<m then countThree (wireIn E ⟨i,p⟩) else countThree (wireIn E z)) +
      countThree (wireIn E (nextJ ⟨i,im⟩))=4
    rw [dif_pos im]
    exact d
  have h := odd_two_regular_cut_sizes odd F close step
  have get (j : Fin m) : countThree (wireIn E j)=2 := by
    have t := h j.val (by have := j.isLt; omega)
    simpa [F,j.isLt] using t
  exact ⟨get j,(outgoing_eq_next_incoming E j).trans (get (nextJ j))⟩

#print axioms selection_of_word
#print axioms all_two_wires
end LongCyclePartite.FlowerBase.CycleCut
