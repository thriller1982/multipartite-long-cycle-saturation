import FlowerCleanColumn

namespace LongCyclePartite.FlowerBase

private theorem left_as_cell {m g : Nat} (hg : g+1<m) (i : Fin 3) :
    cutLeft hg i=cell g (i.val+1) (by omega) (by have := i.isLt; omega) := Fin.ext rfl

private theorem right_as_cell {m g : Nat} (hg : g+1<m) (i : Fin 3) :
    cutRight hg i=cell (g+1) (i.val+1) hg (by have := i.isLt; omega) := Fin.ext rfl

private theorem lane_left {m g : Nat} (hg : g+1<m) (i : Fin 3) :
    laneOf (cutLeft hg i)=i := by
  apply Fin.ext
  change (cutLeft hg i).val%4-1=i.val
  rw [left_as_cell,cell_tip]
  omega

private theorem lane_right {m g : Nat} (hg : g+1<m) (i : Fin 3) :
    laneOf (cutRight hg i)=i := by
  apply Fin.ext
  change (cutRight hg i).val%4-1=i.val
  rw [right_as_cell,cell_tip]
  omega

private theorem crossing_pair_iff {m g : Nat} (hm : 5≤m) (hg : g+1<m)
    {e : Fin (4*m)×Fin (4*m)} (a : modelAdj m e.1 e.2) (i : Fin 3) :
    (crossAt g e.1.val e.2.val ∧ laneOf e.1=i) ↔
      e=(cutLeft hg i,cutRight hg i) ∨ e=(cutRight hg i,cutLeft hg i) := by
  rcases e with ⟨x,y⟩
  constructor
  · rintro ⟨h,ln⟩
    have e := crossing_lanes hm hg a h
    change laneOf x=i at ln
    rw [ln] at e
    rcases e with ⟨l,r⟩|⟨l,r⟩
    · exact Or.inl (Prod.ext l r)
    · exact Or.inr (Prod.ext l r)
  · rintro (eq|eq)
    · cases eq
      exact ⟨Or.inl ⟨by rw [left_as_cell,cell_col], by rw [right_as_cell,cell_col]⟩,lane_left hg i⟩
    · cases eq
      exact ⟨Or.inr ⟨by rw [left_as_cell,cell_col], by rw [right_as_cell,cell_col]⟩,lane_right hg i⟩

private noncomputable def laneTest {m : Nat} (g : Nat) (i : Fin 3) (e : Fin (4*m)×Fin (4*m)) : Bool :=
  @decide (crossAt g e.1.val e.2.val ∧ laneOf e.1=i) (Classical.propDecidable _)

private theorem test_iff {m g : Nat} {i : Fin 3} {e : Fin (4*m)×Fin (4*m)} :
    laneTest g i e=true ↔ crossAt g e.1.val e.2.val ∧ laneOf e.1=i := by
  classical
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

private theorem count_lane_steps {m : Nat} (g : Nat) (i : Fin 3) (p : List (Fin (4*m))) :
    countLane g i p=((InsertPath.steps p).filter (laneTest g i)).length := by
  classical
  induction p with
  | nil => rfl
  | cons x q ih =>
    cases q with
    | nil => rfl
    | cons y q =>
      simp only [countLane,InsertPath.steps, List.filter_cons]
      rw [ih]
      by_cases a : crossAt g x.val y.val ∧ laneOf x=i
      · have d : laneTest g i (x,y)=true := test_iff.mpr a
        simp [a,d,Nat.add_comm]
      · have d : laneTest g i (x,y)=false := Bool.eq_false_iff.mpr (fun z => a (test_iff.mp z))
        simp [a,d]

theorem wire_used_of_step {m g : Nat} (hm : 5≤m) (hg : g+1<m)
    {p : List (Fin (4*m))} (c : chain (modelAdj m) p) {e : Fin (4*m)×Fin (4*m)}
    (em : e∈InsertPath.steps p) (x : crossAt g e.1.val e.2.val) :
    wireUse p g hg (laneOf e.1)=true := by
  apply InsertPath.picked_iff.mpr
  rcases (crossing_pair_iff hm hg (InsertPath.steps_chain c em) (laneOf e.1)).mp ⟨x,rfl⟩ with e|e
  · exact Or.inl (e ▸ em)
  · exact Or.inr (e ▸ em)

theorem count_lane_eq_bit {m g : Nat} (hm : 5≤m) (hg : g+1<m)
    {p : List (Fin (4*m))} (nd : p.Nodup) (c : chain (modelAdj m) p) (i : Fin 3) :
    countLane g i p=bit (wireUse p g hg i) := by
  classical
  rw [count_lane_steps]
  let L := (InsertPath.steps p).filter (laneTest g i)
  let a := cutLeft hg i
  let b := cutRight hg i
  have ln : L.Nodup := (InsertPath.steps_nodup nd).filter _
  have mem {e : Fin (4*m)×Fin (4*m)} :
      e∈L ↔ e∈InsertPath.steps p ∧ (e=(a,b) ∨ e=(b,a)) := by
    constructor
    · intro ee
      obtain ⟨em,ok⟩ := List.mem_filter.mp ee
      exact ⟨em,(crossing_pair_iff hm hg (InsertPath.steps_chain c em) i).mp (test_iff.mp ok)⟩
    · rintro ⟨em, ok⟩
      exact List.mem_filter.mpr ⟨em,test_iff.mpr ((crossing_pair_iff hm hg (InsertPath.steps_chain c em) i).mpr ok)⟩
  cases h : wireUse p g hg i with
  | false =>
    have notm : ¬((a,b)∈InsertPath.steps p ∨ (b,a)∈InsertPath.steps p) := by
      intro mm
      have hh : wireUse p g hg i=true := InsertPath.picked_iff.mpr mm
      simp [h] at hh
    have empty : L=[] := by
      cases hL : L with
      | nil => rfl
      | cons x q =>
        have xm : x∈L := by simp [hL]
        obtain ⟨xm,eq|eq⟩ := mem.mp xm
        exact False.elim (notm (Or.inl (eq ▸ xm)))
        exact False.elim (notm (Or.inr (eq ▸ xm)))
    exact congrArg List.length empty
  | true =>
    have mm : (a,b)∈InsertPath.steps p ∨ (b,a)∈InsertPath.steps p := InsertPath.picked_iff.mp h
    have just {u v : Fin (4*m)} (m₀ : (u,v)∈InsertPath.steps p)
        (choices : ∀ {e}, e∈L → e=(u,v) ∨ e=(v,u)) (used : (u,v)∈L) :
        L.length=1 := by
      have le := LowerPath.sub_length_left_nodup ln (r:=[(u,v)]) (fun {x} xm => by
        rcases choices xm with rfl|e
        · simp
        · exact False.elim (InsertPath.steps_oriented nd u v m₀ (e ▸ (mem.mp xm).1)))
      have lo := LowerPath.sub_length_left_nodup (by simp : ([(u,v)] : List _).Nodup)
        (r:=L) (fun {x} xm => by simp only [List.mem_singleton] at xm; exact xm.symm ▸ used)
      simp at le lo
      omega
    rcases mm with mm|mm
    · exact just mm (fun em => (mem.mp em).2) (mem.mpr ⟨mm,Or.inl rfl⟩)
    · exact just mm (fun em => (mem.mp em).2.symm) (mem.mpr ⟨mm,Or.inr rfl⟩)

#print axioms count_lane_eq_bit
end LongCyclePartite.FlowerBase
