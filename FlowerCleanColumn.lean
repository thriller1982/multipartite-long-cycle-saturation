import FlowerGapMarked

namespace LongCyclePartite.FlowerBase

def cell {m : Nat} (j t : Nat) (hj : j<m) (ht : t<4) : Fin (4*m) :=
  ⟨4*j+t,by omega⟩

@[simp] theorem cell_col {m j t : Nat} (hj : j<m) (ht : t<4) :
    (cell j t hj ht).val/4=j := col_read ht
@[simp] theorem cell_tip {m j t : Nat} (hj : j<m) (ht : t<4) :
    (cell j t hj ht).val%4=t := tip_read ht

theorem coordinates_ext {m : Nat} {u v : Fin (4*m)} (hc : u.val/4=v.val/4) (ht : u.val%4=v.val%4) :
    u=v := by
  apply Fin.ext
  have a := Nat.mod_add_div u.val 4
  have b := Nat.mod_add_div v.val 4
  omega

theorem center_roster {m j : Nat} (hj : j<m) {y : Fin (4*m)}
    (e : modelAdj m (cell j 0 hj (by decide)) y) :
    y∈[cell j 1 hj (by decide),cell j 2 hj (by decide),cell j 3 hj (by decide)] := by
  change FlowerCertificates.adjacent m _ _=true at e
  rw [adjacent_coordinate_iff] at e
  simp [spokeAt] at e
  obtain ⟨co,nt⟩ := e
  have lt : y.val%4<4 := Nat.mod_lt _ (by decide)
  have f : y.val%4=1 ∨ y.val%4=2 ∨ y.val%4=3 := by omega
  rcases f with f|f|f
  · have q : y=cell j 1 hj (by decide) := coordinates_ext (by simpa using co.symm) (by simpa using f)
    simp [q]
  · have q : y=cell j 2 hj (by decide) := coordinates_ext (by simpa using co.symm) (by simpa using f)
    simp [q]
  · have q : y=cell j 3 hj (by decide) := coordinates_ext (by simpa using co.symm) (by simpa using f)
    simp [q]

theorem tip_roster {m j t : Nat} (pos : 0<j) (next : j+1<m) (nt : 0<t) (ht : t<4)
    {y : Fin (4*m)} (e : modelAdj m (cell j t (by omega) ht) y) :
    y∈[cell (j-1) t (by omega) ht,cell (j+1) t next ht,cell j 0 (by omega) (by decide)] := by
  change FlowerCertificates.adjacent m _ _=true at e
  rw [adjacent_coordinate_iff] at e
  simp only [cell_col,cell_tip] at e
  rcases e with ⟨co,sp⟩|⟨_,_,_,w⟩
  · have tip : y.val%4=0 := by
      rcases sp with ⟨q,_⟩|⟨q,_⟩
      · omega
      · exact q
    have q : y=cell j 0 (by omega) (by decide) := coordinates_ext (by simpa using co.symm) (by simpa using tip)
    simp [q]
  · rcases w with ⟨co,tip⟩|⟨co,tip⟩|⟨f,_,_⟩|⟨_,f,_⟩
    · have q : y=cell (j+1) t next ht := coordinates_ext (by simpa using co.symm) (by simpa using tip.symm)
      simp [q]
    · have q : y=cell (j-1) t (by omega) ht := coordinates_ext (by simp; omega) (by simpa using tip.symm)
      simp [q]
    · omega
    · omega

def bit (a : Bool) : Nat := if a then 1 else 0
theorem bit_le (a : Bool) : bit a≤1 := by cases a <;> decide

theorem filter_three {V : Type} (f : V→Bool) (x y z : V) :
    ([x,y,z].filter f).length=bit (f x)+bit (f y)+bit (f z) := by
  cases a : f x <;> cases b : f y <;> cases c : f z <;> simp [a,b,c,bit]

theorem picked_symm {V : Type} [BEq V] (p : List V) (x y : V) :
    InsertPath.picked p x y=InsertPath.picked p y x := by simp [InsertPath.picked,Bool.or_comm]

private theorem picked_adj {m : Nat} {p : List (Fin (4*m))}
    (c : chain (modelAdj m) p) {x y : Fin (4*m)} (a : InsertPath.picked p x y=true) :
    modelAdj m x y := by
  rcases InsertPath.picked_iff.mp a with a|a
  · exact InsertPath.steps_chain c a
  · exact adjacent_model_symm (InsertPath.steps_chain c a)

def wireUse {m : Nat} (p : List (Fin (4*m))) (g : Nat) (hg : g+1<m) (i : Fin 3) : Bool :=
  InsertPath.picked p (cutLeft hg i) (cutRight hg i)

def useTotal {m : Nat} (p : List (Fin (4*m))) (g : Nat) (hg : g+1<m) : Nat :=
  bit (wireUse p g hg 0)+bit (wireUse p g hg 1)+bit (wireUse p g hg 2)

private theorem roster_center_nodup {m j : Nat} (hj : j<m) :
    ([cell j 1 hj (by decide),cell j 2 hj (by decide),cell j 3 hj (by decide)] : List (Fin (4*m))).Nodup := by
  simp [List.nodup_cons]
  repeat' constructor
  all_goals intro h; have p := congrArg Fin.val h; simp [cell] at p

private theorem roster_tip_nodup {m j t : Nat} (pos : 0<j) (next : j+1<m) (ht : t<4) :
    ([cell (j-1) t (by omega) ht,cell (j+1) t next ht,cell j 0 (by omega) (by decide)] :
      List (Fin (4*m))).Nodup := by
  simp [List.nodup_cons]
  repeat' constructor
  all_goals intro h; have p := congrArg (fun x : Fin (4*m) => x.val/4) h; simp at p <;> omega

set_option maxHeartbeats 800000 in
theorem ordinary_clean_usable {m j : Nat} (pos : 0<j) (next : j+1<m)
    {p : List (Fin (4*m))} {a b : Fin (4*m)} (nd : p.Nodup) (c : chain (modelAdj m) p)
    (h : p.head?=some a) (t : p.getLast?=some b)
    (full : ∀ x : Fin (4*m), x.val/4=j → x∈p ∧ x≠a ∧ x≠b) :
    (useTotal p (j-1) (by omega)=1 ∨ useTotal p (j-1) (by omega)=2) ∨
    (useTotal p j next=1 ∨ useTotal p j next=2) := by
  let cl := cell j 0 (by omega : j<m) (by decide)
  let sp (i : Fin 3) := bit (InsertPath.picked p cl (cell j (i.val+1) (by omega : j<m) (by have := i.isLt; omega)))
  have deg : ∀ x : Fin (4*m), x.val/4=j → LowerPath.degreeAt (InsertPath.steps p) x=2 := by
    intro x xj
    obtain ⟨xm,xa,xb⟩ := full x xj
    exact InsertPath.internal_degree_two nd h t xm xa xb
  have center : sp 0+sp 1+sp 2=2 := by
    have roster := InsertPath.degree_as_filter_roster nd (roster_center_nodup (by omega : j<m))
      (fun _ q => center_roster (by omega : j<m) (picked_adj c q))
    rw [filter_three] at roster
    have dd := deg cl (by simp [cl])
    exact roster.symm.trans dd
  have tip : ∀ i : Fin 3, bit (wireUse p (j-1) (by omega) i)+bit (wireUse p j next i)+sp i=2 := by
    intro i
    have it := i.isLt
    have nt : i.val+1<4 := by omega
    have roster := InsertPath.degree_as_filter_roster nd (roster_tip_nodup pos next nt)
      (fun _ q => tip_roster pos next (by omega : 0<i.val+1) nt (picked_adj c q))
    rw [filter_three] at roster
    have dd := deg (cell j (i.val+1) (by omega) nt) (by simp)
    have ll : cutLeft (by omega : (j-1)+1<m) i=cell (j-1) (i.val+1) (by omega) nt :=
      Fin.ext (by rfl)
    have lr : cutRight (by omega : (j-1)+1<m) i=cell j (i.val+1) (by omega) nt := by
      apply Fin.ext
      change 4*(j-1+1)+i.val+1=4*j+(i.val+1)
      omega
    have rl : cutLeft next i=cell j (i.val+1) (by omega) nt := Fin.ext (by rfl)
    have rr : cutRight next i=cell (j+1) (i.val+1) next nt := Fin.ext (by rfl)
    let l := cell (j-1) (i.val+1) (by omega : j-1<m) nt
    let x := cell j (i.val+1) (by omega : j<m) nt
    let r := cell (j+1) (i.val+1) next nt
    have same {u v u' v' : Fin (4*m)} (a : u=u') (b : v=v') :
        InsertPath.picked p u v=InsertPath.picked p u' v' := by cases a; cases b; rfl
    have left : wireUse p (j-1) (by omega) i=InsertPath.picked p x l :=
      (same ll lr).trans (picked_symm p l x)
    have right : wireUse p j next i=InsertPath.picked p x r := same rl rr
    have spoke : sp i=bit (InsertPath.picked p x cl) := congrArg bit (picked_symm p cl x)
    rw [left,right,spoke]
    exact roster.symm.trans dd
  have lim : ∀ g (hg : g+1<m), useTotal p g hg≤3 := by
    intro g hg
    unfold useTotal
    have h0 := bit_le (wireUse p g hg 0)
    have h1 := bit_le (wireUse p g hg 1)
    have h2 := bit_le (wireUse p g hg 2)
    omega
  have raw := FlowerPump.clean_cut (lim (j-1) (by omega)) (lim j next) center (tip 0) (tip 1) (tip 2)
  rcases raw with a|a|a|a
  · exact Or.inl (Or.inl a)
  · exact Or.inl (Or.inr a)
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr a)

#print axioms ordinary_clean_usable
end LongCyclePartite.FlowerBase
