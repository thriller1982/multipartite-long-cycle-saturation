import FlowerPumpFour
import FlowerBoundedPath

namespace LongCyclePartite.FlowerBase

def hostCoord (x : Nat) : Nat×Nat := (x/4,x%4)

theorem hostCoord_flatten {x : Nat} : flatten (hostCoord x)=x := by
  have h := Nat.mod_add_div x 4
  simp [flatten,hostCoord]
  omega

theorem col_read {j t : Nat} (h : t<4) : (4*j+t)/4=j := by omega
theorem tip_read {j t : Nat} (h : t<4) : (4*j+t)%4=t := by omega

def shiftColumn (gap j : Nat) := if gap<j then j+4 else j

def shiftPoint {m : Nat} (gap : Nat) (x : Fin (4*m)) : Fin (4*(m+4)) :=
  ⟨4*shiftColumn gap (x.val/4)+x.val%4,by
    have hl := x.isLt
    have hh := Nat.mod_add_div x.val 4
    unfold shiftColumn
    split <;> omega⟩

theorem shiftPoint_col {m : Nat} (gap : Nat) (x : Fin (4*m)) :
    (shiftPoint gap x).val/4=shiftColumn gap (x.val/4) := col_read (Nat.mod_lt _ (by decide))
theorem shiftPoint_tip {m : Nat} (gap : Nat) (x : Fin (4*m)) :
    (shiftPoint gap x).val%4=x.val%4 := tip_read (Nat.mod_lt _ (by decide))

theorem shiftPoint_inj {m : Nat} (gap : Nat) {a b : Fin (4*m)} (e : shiftPoint gap a=shiftPoint gap b) :
    a=b := by
  have co := congrArg (fun z : Fin (4*(m+4)) => z.val/4) e
  have ti := congrArg (fun z : Fin (4*(m+4)) => z.val%4) e
  change (shiftPoint gap a).val/4=(shiftPoint gap b).val/4 at co
  change (shiftPoint gap a).val%4=(shiftPoint gap b).val%4 at ti
  rw [shiftPoint_col,shiftPoint_col] at co
  rw [shiftPoint_tip,shiftPoint_tip] at ti
  have q : a.val/4=b.val/4 := by
    unfold shiftColumn at co
    by_cases h : gap<a.val/4 <;> by_cases k : gap<b.val/4 <;> simp [h,k] at co <;> omega
  have pa := Nat.mod_add_div a.val 4
  have pb := Nat.mod_add_div b.val 4
  exact Fin.ext (by omega)

def insertPoint {m : Nat} (gap : Nat) (hg : gap+1<m) (w : Fin 16) : Fin (4*(m+4)) :=
  ⟨4*(gap+1)+w.val,by have := w.isLt; omega⟩

theorem insertPoint_col {m : Nat} {gap : Nat} (hg : gap+1<m) (w : Fin 16) :
    (insertPoint gap hg w).val/4=gap+1+w.val/4 := by
  change (4*(gap+1)+w.val)/4=gap+1+w.val/4
  omega
theorem insertPoint_tip {m : Nat} {gap : Nat} (hg : gap+1<m) (w : Fin 16) :
    (insertPoint gap hg w).val%4=w.val%4 := by
  change (4*(gap+1)+w.val)%4=w.val%4
  omega

theorem insertPoint_inj {m gap : Nat} (hg : gap+1<m) {u v : Fin 16}
    (h : insertPoint gap hg u=insertPoint gap hg v) : u=v := by
  have h := congrArg Fin.val h
  change 4*(gap+1)+u.val=4*(gap+1)+v.val at h
  exact Fin.ext (by omega)

theorem inserted_fresh {m gap : Nat} (hg : gap+1<m) (x : Fin (4*m)) (w : Fin 16) :
    shiftPoint gap x≠insertPoint gap hg w := by
  intro eq
  have co := congrArg (fun u : Fin (4*(m+4)) => u.val/4) eq
  change (shiftPoint gap x).val/4=(insertPoint gap hg w).val/4 at co
  rw [shiftPoint_col,insertPoint_col] at co
  have wlt := w.isLt
  unfold shiftColumn at co
  by_cases h : gap<x.val/4 <;> simp [h] at co <;> omega

def crossAt (gap u v : Nat) : Prop :=
  (u/4=gap ∧ v/4=gap+1) ∨ (v/4=gap ∧ u/4=gap+1)

def spokeAt (a b : Nat) : Prop := (a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0)
def wiresAt (m j k a b : Nat) : Prop :=
  (j+1=k ∧ a=b) ∨ (k+1=j ∧ a=b) ∨
  (j+1=m ∧ k=0 ∧ swing a=b) ∨ (k+1=m ∧ j=0 ∧ swing b=a)

theorem adjacent_coordinate_iff {m u v : Nat} :
    FlowerCertificates.adjacent m u v=true ↔
      (u/4=v/4 ∧ spokeAt (u%4) (v%4)) ∨
      (u/4≠v/4 ∧ u%4≠0 ∧ v%4≠0 ∧ wiresAt m (u/4) (v/4) (u%4) (v%4)) := by
  by_cases h : u/4=v/4
  · simp [FlowerCertificates.adjacent,h,spokeAt]
  · simp [FlowerCertificates.adjacent,h,wiresAt,swing,and_assoc,or_assoc]

theorem adjacent_same_of_coords {m u v : Nat} (hq : u/4=v/4) (h : spokeAt (u%4) (v%4)) :
    FlowerCertificates.adjacent m u v=true :=
  adjacent_coordinate_iff.mpr (Or.inl ⟨hq,h⟩)

theorem adjacent_ordinary_wire {m u v : Nat}
    (c : u/4+1=v/4) (nz : u%4≠0) (t : u%4=v%4) :
    FlowerCertificates.adjacent m u v=true := by
  apply adjacent_coordinate_iff.mpr
  exact Or.inr ⟨by omega,nz,(t ▸ nz),Or.inl ⟨c,t⟩⟩

theorem adjacent_model_symm {m u v : Nat} (e : FlowerCertificates.adjacent m u v=true) :
    FlowerCertificates.adjacent m v u=true := by
  rw [adjacent_coordinate_iff] at e ⊢
  rcases e with ⟨h,c⟩|⟨h,u0,v0,c⟩
  · exact Or.inl ⟨h.symm,c.symm⟩
  · apply Or.inr
    refine ⟨h.symm,v0,u0,?_⟩
    rcases c with ⟨t,a⟩|⟨t,a⟩|⟨t,a,b⟩|⟨t,a,b⟩
    · exact Or.inr (Or.inl ⟨t,a.symm⟩)
    · exact Or.inl ⟨t,a.symm⟩
    · exact Or.inr (Or.inr (Or.inr ⟨t,a,b⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨t,a,b⟩))

private theorem shift_consecutive {gap j k : Nat} (e : j+1=k) (h : j≠gap) :
    shiftColumn gap j+1=shiftColumn gap k := by
  unfold shiftColumn
  by_cases a : gap<j <;> by_cases b : gap<k <;> simp [a,b] <;> omega

theorem unaffected_adjacent {m gap : Nat} (hg : gap+1<m) {u v : Fin (4*m)}
    (e : FlowerCertificates.adjacent m u.val v.val=true) (ok : ¬crossAt gap u.val v.val) :
    FlowerCertificates.adjacent (m+4) (shiftPoint gap u).val (shiftPoint gap v).val=true := by
  have uE : u.val/4<m := by have := u.isLt; omega
  have vE : v.val/4<m := by have := v.isLt; omega
  rw [adjacent_coordinate_iff] at e ⊢
  simp only [shiftPoint_col,shiftPoint_tip]
  rcases e with ⟨c,sp⟩|⟨c,un,vn,wi⟩
  · exact Or.inl ⟨congrArg (shiftColumn gap) c,sp⟩
  · have shNe : shiftColumn gap (u.val/4)≠shiftColumn gap (v.val/4) := by
      intro q
      unfold shiftColumn at q
      by_cases a : gap<u.val/4 <;> by_cases b : gap<v.val/4 <;> simp [a,b] at q <;> omega
    refine Or.inr ⟨shNe,un,vn,?_⟩
    rcases wi with ⟨c0,eq⟩|⟨c0,eq⟩|⟨um,vz,eQ⟩|⟨vm,uz,eQ⟩
    · have h : u.val/4≠gap := fun q => ok (Or.inl ⟨q,c0.symm.trans (congrArg (·+1) q)⟩)
      exact Or.inl ⟨shift_consecutive c0 h,eq⟩
    · have h : v.val/4≠gap := fun q => ok (Or.inr ⟨q,c0.symm.trans (congrArg (·+1) q)⟩)
      exact Or.inr (Or.inl ⟨shift_consecutive c0 h,eq⟩)
    · have uSh : gap<u.val/4 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨by simp [shiftColumn,uSh]; omega,by simp [shiftColumn,vz],eQ⟩))
    · have vSh : gap<v.val/4 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨by simp [shiftColumn,vSh]; omega,by simp [shiftColumn,uz],eQ⟩))

theorem four_strip_adjacent {m gap : Nat} (hg : gap+1<m) {u v : Fin 16}
    (e : FlowerPump.stripFourAdj u v) :
    FlowerCertificates.adjacent (m+4) (insertPoint gap hg u).val (insertPoint gap hg v).val=true := by
  unfold FlowerPump.stripFourAdj FlowerPump.stripFourAdjB at e
  by_cases h : u.val/4=v.val/4
  · have sp : spokeAt (u.val%4) (v.val%4) := by simpa [h,spokeAt] using e
    exact adjacent_same_of_coords (by simp [insertPoint_col,h]) (by simpa [insertPoint_tip] using sp)
  · have two : (u.val/4+1=v.val/4 ∨ v.val/4+1=u.val/4) ∧ u.val%4=v.val%4 ∧ u.val%4≠0 := by
      simpa [h,and_assoc] using e
    obtain ⟨which,t,n⟩ := two
    rcases which with eq|eq
    · apply adjacent_ordinary_wire
      · simp [insertPoint_col]; omega
      · simpa [insertPoint_tip] using n
      · simp [insertPoint_tip,t]
    · apply adjacent_model_symm
      apply adjacent_ordinary_wire
      · simp [insertPoint_col]; omega
      · simpa [insertPoint_tip,←t] using n
      · simp [insertPoint_tip,t]

#print axioms unaffected_adjacent
#print axioms four_strip_adjacent
end LongCyclePartite.FlowerBase