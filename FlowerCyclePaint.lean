import FlowerCycleAdvance

namespace LongCyclePartite.FlowerBase.CycleCut

def ofPoint {m : Nat} (x : Fin (4*m)) : Fin m := ⟨x.val/4,by have := x.isLt; omega⟩

theorem point_form {m : Nat} (x : Fin (4*m)) :
    x=center (ofPoint x).val (ofPoint x).isLt ∨ x=tip (ofPoint x).val (ofPoint x).isLt (laneOf x) := by
  by_cases z : x.val%4=0
  · exact Or.inl (coordinates_ext (by simp [ofPoint]) (by simp [z]))
  · apply Or.inr
    apply coordinates_ext
    · simp [ofPoint]
    · simp only [tip_tip]
      unfold laneOf
      change x.val%4=x.val%4-1+1
      omega

def paintOf {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (start : Frame) (x : Fin (4*m)) : Bool :=
  let j := ofPoint x
  let k := frames E start j.val
  let d := absentLane (wireOut E j)
  if x.val%4=0 then centerPaint k d else tipPaint k d (laneOf x)

theorem paint_center {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (start : Frame) (j : Fin m) :
    paintOf E start (center j.val j.isLt)=centerPaint (frames E start j.val) (absentLane (wireOut E j)) := by
  have co : ofPoint (center j.val j.isLt)=j := Fin.ext (by simp [ofPoint])
  simp [paintOf,co]

theorem paint_tip {m : Nat} (E : List (Fin (4*m)×Fin (4*m))) (start : Frame) (j : Fin m) (i : Lane) :
    paintOf E start (tip j.val j.isLt i)=tipPaint (frames E start j.val) (absentLane (wireOut E j)) i := by
  have co : ofPoint (tip j.val j.isLt i)=j := Fin.ext (by simp [ofPoint])
  have ti : laneOf (tip j.val j.isLt i)=i := by
    apply Fin.ext
    change (tip j.val j.isLt i).val%4-1=i.val
    rw [tip_tip]
    omega
  simp [paintOf,co,ti]

theorem paints_spoke {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame)
    (base : start.fits (wireIn E ⟨0,by omega⟩)) (j : Fin m) (i : Lane)
    (use : spokeUse E j i=true) :
    paintOf E start (tip j.val j.isLt i)=paintOf E start (center j.val j.isLt) := by
  rw [paint_tip,paint_center]
  exact spoke_paints _ (frame_in_fit hm odd C start base j) (all_two_wires hm odd C j).2 (tip_two hm C j) use

theorem paints_out {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame)
    (base : start.fits (wireIn E ⟨0,by omega⟩)) (j : Fin m) (i : Lane)
    (use : wireOut E j i=true) :
    paintOf E start (tip j.val j.isLt i)=
      paintOf E start (tip (nextJ j).val (nextJ j).isLt (nextLane m j.val i)) := by
  let f := frames E start j.val
  let g := frames E start (j.val+1)
  let d := absentLane (wireOut E j)
  let k := frames E start (nextJ j).val
  have r : g=f.swap f.c d := frame_step E start j
  have sel := frame_out_fit hm odd C start j
  have ne : f.c≠d := missing_moves f (frame_in_fit hm odd C start base j) (all_two_wires hm odd C j).2 (tip_two hm C j)
  have paints := right_paints f d ne
  rw [←r] at paints
  have left := left_paints k (absentLane (wireOut E (nextJ j)))
  have shift := next_frame_exact hm odd C start base j
  have alignA : nextLane m j.val g.a=k.a := (nextFrame_a j g).symm.trans (congrArg Frame.a shift)
  have alignB : nextLane m j.val g.b=k.b := (nextFrame_b j g).symm.trans (congrArg Frame.b shift)
  rw [paint_tip,paint_tip]
  rcases (Frame.used_iff sel).mp use with rfl|rfl
  · rw [alignA]
    exact paints.1.trans left.1.symm
  · rw [alignB]
    exact paints.2.trans left.2.symm

def prevJ {m : Nat} (j : Fin m) : Fin m := ⟨previousCol m j.val,previous_lt j.isLt⟩

private theorem next_prevC {m : Nat} (j : Fin m) : nextJ (prevJ j)=j := Fin.ext (next_previous j.isLt)

private theorem next_prevL {m : Nat} (j : Fin m) (i : Lane) :
    nextLane m (prevJ j).val (prevLane j.val i)=i := by
  unfold prevJ nextLane prevLane previousCol
  by_cases eq : j.val=0
  · have mlt := j.isLt
    have e : m-1+1=m := by omega
    simp [eq,e,seamLane_invol]
  · have ne : j.val-1+1≠m := by have := j.isLt; omega
    simp [eq,ne]

theorem paints_in {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame)
    (base : start.fits (wireIn E ⟨0,by omega⟩)) (j : Fin m) (i : Lane)
    (use : wireIn E j i=true) :
    paintOf E start (tip j.val j.isLt i)=
      paintOf E start (tip (prevJ j).val (prevJ j).isLt (prevLane j.val i)) := by
  have eq : tip (nextJ (prevJ j)).val (nextJ (prevJ j)).isLt
      (nextLane m (prevJ j).val (prevLane j.val i))=tip j.val j.isLt i := by
    apply coordinates_ext
    · simpa only [tip_col] using congrArg Fin.val (next_prevC j)
    · simp [next_prevL]
  have z : wireOut E (prevJ j) (prevLane j.val i)=true := by
    unfold wireOut
    change uses E _ (tip (nextJ (prevJ j)).val (nextJ (prevJ j)).isLt
      (nextLane m (prevJ j).val (prevLane j.val i)))=true
    rw [eq,uses_symm]
    exact use
  have p := paints_out hm odd C start base (prevJ j) (prevLane j.val i) z
  rw [eq] at p
  exact p.symm

theorem paints_all_used {m : Nat} (hm : 5≤m) (odd : m%2=1)
    {E : List (Fin (4*m)×Fin (4*m))} (C : CycleSelection E) (start : Frame)
    (base : start.fits (wireIn E ⟨0,by omega⟩)) (x y : Fin (4*m)) (use : uses E x y=true) :
    paintOf E start x=paintOf E start y := by
  let j := ofPoint x
  rcases point_form x with cen|ti
  · have used : uses E (center j.val j.isLt) y=true := cen ▸ use
    have ys := FlowerBase.center_roster j.isLt (C.known (center j.val j.isLt) y used)
    change y∈[tip j.val j.isLt 0,tip j.val j.isLt 1,tip j.val j.isLt 2] at ys
    have yy : y=tip j.val j.isLt 0 ∨ y=tip j.val j.isLt 1 ∨ y=tip j.val j.isLt 2 := by
      simpa using ys
    have one {i : Lane} (e : y=tip j.val j.isLt i) : paintOf E start x=paintOf E start y := by
      have u : spokeUse E j i=true := by unfold spokeUse; rw [uses_symm,←e]; exact used
      rw [show x=center j.val j.isLt from cen,e]
      exact (paints_spoke hm odd C start base j i u).symm
    exact yy.elim one (fun o => o.elim one one)
  · let i := laneOf x
    have used : uses E (tip j.val j.isLt i) y=true := ti ▸ use
    have ys := tip_neighbors hm j.isLt i (C.known (tip j.val j.isLt i) y used)
    have yy : y=tip (prevJ j).val (prevJ j).isLt (prevLane j.val i) ∨
        y=tip (nextJ j).val (nextJ j).isLt (nextLane m j.val i) ∨ y=center j.val j.isLt := by
      simpa [nextJ,prevJ] using ys
    rcases yy with py|ny|sp
    · have u : wireIn E j i=true := by rw [py] at used; exact used
      exact (congrArg (paintOf E start) ti).trans ((paints_in hm odd C start base j i u).trans
        (congrArg (paintOf E start) py).symm)
    · have u : wireOut E j i=true := by rw [ny] at used; exact used
      exact (congrArg (paintOf E start) ti).trans ((paints_out hm odd C start base j i u).trans
        (congrArg (paintOf E start) ny).symm)
    · have u : spokeUse E j i=true := by rw [sp] at used; exact used
      exact (congrArg (paintOf E start) ti).trans ((paints_spoke hm odd C start base j i u).trans
        (congrArg (paintOf E start) sp).symm)

theorem raw_flower_non_hamilton {m : Nat} (hm : 5≤m) (odd : m%2=1) :
    ¬longCycle (modelAdj m) (4*m) := by
  rintro ⟨p,a,b,pn,ch,hd,tl,cl,len,_⟩
  let E := edges p a b
  have C : CycleSelection E := selection_of_word hm pn ch cl hd tl len
  let z : Fin m := ⟨0,by omega⟩
  obtain ⟨start,base⟩ := from_two (wireIn E z) (all_two_wires hm odd C z).1
  let paint := paintOf E start
  let a' := tip z.val z.isLt start.a
  let b' := tip z.val z.isLt start.b
  have colors := left_paints start (absentLane (wireOut E z))
  have p₀ : paint a'=false := (paint_tip E start z start.a).trans colors.1
  have p₁ : paint b'=true := (paint_tip E start z start.b).trans colors.2
  exact no_closed_hamilton_coloring paint (x:=a') (y:=b') pn len (paints_all_used hm odd C start base) (by rw [p₀,p₁]; decide)

#print axioms raw_flower_non_hamilton
end LongCyclePartite.FlowerBase.CycleCut
