import FlowerCycleFrames

namespace LongCyclePartite.FlowerBase.CycleCut

def frames {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (start : Frame) : Nat → Frame
  | 0 => start
  | j+1 => if h : j<m then
      let previous := frames E start j
      previous.swap previous.c (absentLane (wireOut E ⟨j,h⟩))
    else frames E start j

theorem frame_step {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (start : Frame) (j : Fin m) :
    frames E start (j.val+1) =
      let f := frames E start j.val
      f.swap f.c (absentLane (wireOut E j)) := by
  simp [frames,j.isLt]

theorem frame_out_fit {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame) (j : Fin m) :
    (frames E start (j.val+1)).fits (wireOut E j) := by
  rw [frame_step]
  exact advance_match _ (all_two_wires hm odd C j).2

def nextFrame {m : Nat} (j : Fin m) (k : Frame) : Frame :=
  if j.val+1=m then k.swap 1 2 else k

theorem nextFrame_a {m : Nat} (j : Fin m) (k : Frame) :
    (nextFrame j k).a=nextLane m j.val k.a := by
  unfold nextFrame nextLane
  split <;> simp [Frame.swap,seamLane, *]
theorem nextFrame_b {m : Nat} (j : Fin m) (k : Frame) :
    (nextFrame j k).b=nextLane m j.val k.b := by
  unfold nextFrame nextLane
  split <;> simp [Frame.swap,seamLane, *]
theorem nextFrame_c {m : Nat} (j : Fin m) (k : Frame) :
    (nextFrame j k).c=nextLane m j.val k.c := by
  unfold nextFrame nextLane
  split <;> simp [Frame.swap,seamLane, *]

theorem next_frame_fit {m : Nat} {E : List (Fin (4*m)×Fin (4*m))} (j : Fin m) {k : Frame}
    (h : k.fits (wireOut E j)) : (nextFrame j k).fits (wireIn E (nextJ j)) := by
  unfold Frame.fits
  rw [nextFrame_a,nextFrame_b,nextFrame_c,wire_link,wire_link,wire_link]
  exact h

theorem frame_in_fit {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame)
    (base : start.fits (wireIn E ⟨0,by omega⟩)) (j : Fin m) :
    (frames E start j.val).fits (wireIn E j) := by
  rcases j with ⟨i,im⟩
  cases i with
  | zero => exact base
  | succ i =>
    have ai : i<m := by omega
    let j : Fin m := ⟨i,ai⟩
    have it := frame_out_fit hm odd C start j
    have last : ¬i+1=m := by omega
    have eq : nextJ j=(⟨i+1,im⟩ : Fin m) := Fin.ext (by change nextColumn m i=i+1; simp [nextColumn,last])
    have f := next_frame_fit j it
    change (nextFrame j (frames E start (i+1))).fits (wireIn E (nextJ j)) at f
    rw [eq] at f
    simpa [nextFrame,j,last] using f

theorem frame_sign {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame)
    (base : start.fits (wireIn E ⟨0,by omega⟩)) :
    ∀ q≤m, (frames E start q).faceSign=(if q%2=0 then start.faceSign else !start.faceSign) := by
  intro q
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro hq
    have h : q<m := by omega
    let j : Fin m := ⟨q,h⟩
    have a := frame_in_fit hm odd C start base j
    have ne := missing_moves (frames E start q) a (all_two_wires hm odd C j).2 (tip_two hm C j)
    have edge := Frame.toggle (frames E start q) ne
    change ((frames E start q).swap (frames E start q).c (absentLane (wireOut E j))).faceSign =
      !(frames E start q).faceSign at edge
    rw [←frame_step E start j] at edge
    change (frames E start (q+1)).faceSign = !(frames E start q).faceSign at edge
    rw [edge,ih (by omega)]
    by_cases v : q%2=0
    · have vo : (q+1)%2≠0 := by omega
      simp [v,vo]
    · have vo : (q+1)%2=0 := by omega
      simp [v,vo]

theorem frame_closed {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame)
    (base : start.fits (wireIn E ⟨0,by omega⟩)) :
    (frames E start m).swap 1 2=start := by
  let j : Fin m := ⟨m-1,by omega⟩
  have zz : j.val+1=m := by change m-1+1=m; omega
  have next : nextJ j=(⟨0,by omega⟩ : Fin m) := Fin.ext (by change nextColumn m j.val=0; simp [nextColumn,zz])
  have out := frame_out_fit hm odd C start j
  have h := next_frame_fit j out
  rw [next] at h
  have h₀ : nextFrame j (frames E start (j.val+1))=(frames E start m).swap 1 2 := by
    simp [nextFrame,zz]
  rw [h₀] at h
  apply Frame.close ((start.unused_iff base).mp h.2.2)
  have parity := frame_sign hm odd C start base m (Nat.le_refl _)
  have ne : m%2≠0 := by omega
  rw [if_neg ne] at parity
  rw [Frame.toggle _ (by decide : (1:Lane)≠2),parity,Bool.not_not]

theorem next_frame_exact {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame)
    (base : start.fits (wireIn E ⟨0,by omega⟩)) (j : Fin m) :
    nextFrame j (frames E start (j.val+1))=frames E start (nextJ j).val := by
  by_cases last : j.val+1=m
  · have co : (nextJ j).val=0 := by change nextColumn m j.val=0; simp [nextColumn,last]
    rw [co]
    unfold nextFrame
    rw [if_pos last,last]
    exact frame_closed hm odd C start base
  · have co : (nextJ j).val=j.val+1 := by change nextColumn m j.val=j.val+1; simp [nextColumn,last]
    simp [nextFrame,last,co]

#print axioms frame_closed
#print axioms next_frame_exact
end LongCyclePartite.FlowerBase.CycleCut
