import FlowerBlankRun

namespace LongCyclePartite.FlowerBase

def twistTip (t : Nat) : Nat := if t=0 then 0 else swing t

theorem twist_lt {t : Nat} (h : t<4) : twistTip t<4 := by
  unfold twistTip swing
  split <;> (try split) <;> omega
theorem twist_zero_iff {t : Nat} (h : t<4) : twistTip t=0 ↔ t=0 := by
  unfold twistTip swing
  split <;> (try split) <;> omega
theorem twist_twice {t : Nat} (h : t<4) : twistTip (twistTip t)=t := by
  have a : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases a with rfl|rfl|rfl|rfl <;> decide

def turnedCol (m h j : Nat) : Nat := if m≤j+h then j+h-m else j+h
def turnedTip (m h j t : Nat) : Nat := if m≤j+h then twistTip t else t

theorem turned_bound {m h j : Nat} (hh : h<m) (hj : j<m) :
    turnedCol m h j<m := by unfold turnedCol; split <;> omega
theorem turned_tip_bound {m h j t : Nat} (ht : t<4) :
    turnedTip m h j t<4 := by unfold turnedTip; split; exact twist_lt ht; exact ht
theorem turned_tip_zero {m h j t : Nat} (ht : t<4) :
    turnedTip m h j t=0 ↔ t=0 := by unfold turnedTip; split; exact twist_zero_iff ht; rfl

def turn {m : Nat} (h : Nat) (hh : h<m) (x : Fin (4*m)) : Fin (4*m) :=
  cell (turnedCol m h (x.val/4)) (turnedTip m h (x.val/4) (x.val%4))
    (turned_bound hh (by have := x.isLt; omega)) (turned_tip_bound (Nat.mod_lt _ (by decide)))

@[simp] theorem turn_col {m h : Nat} (hh : h<m) (x : Fin (4*m)) :
    (turn h hh x).val/4=turnedCol m h (x.val/4) := cell_col _ _
@[simp] theorem turn_tip {m h : Nat} (hh : h<m) (x : Fin (4*m)) :
    (turn h hh x).val%4=turnedTip m h (x.val/4) (x.val%4) := cell_tip _ _

theorem turned_col_inj {m h j k : Nat} (jm : j<m) (km : k<m)
    (e : turnedCol m h j=turnedCol m h k) : j=k := by
  unfold turnedCol at e
  by_cases a : m≤j+h <;> by_cases b : m≤k+h <;> simp [a,b] at e <;> omega

theorem turn_inj {m h : Nat} (hh : h<m) {u v : Fin (4*m)} (e : turn h hh u=turn h hh v) :
    u=v := by
  have uc : u.val/4<m := by have := u.isLt; omega
  have vc : v.val/4<m := by have := v.isLt; omega
  have ut : u.val%4<4 := Nat.mod_lt _ (by decide)
  have vt : v.val%4<4 := Nat.mod_lt _ (by decide)
  have co : turnedCol m h (u.val/4)=turnedCol m h (v.val/4) := by
    simpa only [turn_col] using congrArg (fun x : Fin (4*m) => x.val/4) e
  have j := turned_col_inj uc vc co
  have te : turnedTip m h (u.val/4) (u.val%4)=turnedTip m h (v.val/4) (v.val%4) := by
    simpa only [turn_tip] using congrArg (fun x : Fin (4*m) => x.val%4) e
  rw [j] at te
  apply coordinates_ext j
  unfold turnedTip at te
  by_cases x : m≤v.val/4+h
  · simp [x] at te
    exact (twist_twice ut).symm.trans ((congrArg twistTip te).trans (twist_twice vt))
  · simpa [x] using te

private theorem turn_ordinary_forward {m h j k t : Nat} (jk : j+1=k) (t0 : t≠0) :
    wiresAt m (turnedCol m h j) (turnedCol m h k) (turnedTip m h j t) (turnedTip m h k t) := by
  by_cases a : m≤j+h <;> by_cases b : m≤k+h
  · exact Or.inl ⟨by simp [turnedCol,a,b]; omega,by simp [turnedTip,a,b]⟩
  · omega
  · exact Or.inr (Or.inr (Or.inl ⟨by simp [turnedCol,a]; omega,
      by simp [turnedCol,b]; omega,by simp [turnedTip,a,b,twistTip,t0]⟩))
  · exact Or.inl ⟨by simp [turnedCol,a,b]; omega,by simp [turnedTip,a,b]⟩

private theorem turn_seam_forward {m h j k a b : Nat} (hh : h<m)
    (jlast : j+1=m) (k0 : k=0) (a0 : a≠0) (sw : swing a=b) :
    wiresAt m (turnedCol m h j) (turnedCol m h k) (turnedTip m h j a) (turnedTip m h k b) := by
  subst k
  by_cases hz : h=0
  · subst h
    have jn : ¬m≤j := by omega
    have zn : ¬m≤0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨by simp [turnedCol,jn,jlast],by simp [turnedCol,zn],
      by simp [turnedTip,jn,zn,sw]⟩))
  · have jn : m≤j+h := by omega
    have zn : ¬m≤h := by omega
    exact Or.inl ⟨by simp [turnedCol,jn,zn]; omega,by simp [turnedTip,jn,zn,twistTip,a0,sw]⟩

private theorem wires_flip {m j k a b : Nat} :
    wiresAt m j k a b → wiresAt m k j b a := by
  rintro (⟨c,t⟩|⟨c,t⟩|⟨c,z,t⟩|⟨c,z,t⟩)
  · exact Or.inr (Or.inl ⟨c,t.symm⟩)
  · exact Or.inl ⟨c,t.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨c,z,t⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨c,z,t⟩))

theorem turn_adj {m h : Nat} (hh : h<m) {u v : Fin (4*m)}
    (e : modelAdj m u v) : modelAdj m (turn h hh u) (turn h hh v) := by
  change FlowerCertificates.adjacent m _ _=true at e ⊢
  rw [adjacent_coordinate_iff] at e ⊢
  simp only [turn_col,turn_tip]
  have ul : u.val/4<m := by have := u.isLt; omega
  have vl : v.val/4<m := by have := v.isLt; omega
  have ut : u.val%4<4 := Nat.mod_lt _ (by decide)
  have vt : v.val%4<4 := Nat.mod_lt _ (by decide)
  rcases e with ⟨jc,s⟩|⟨ne,u0,v0,w⟩
  · apply Or.inl
    exact ⟨congrArg (turnedCol m h) jc,
      (s.elim (fun a => Or.inl ⟨(turned_tip_zero ut).mpr a.1,fun e => a.2 ((turned_tip_zero vt).mp e)⟩)
        (fun a => Or.inr ⟨(turned_tip_zero vt).mpr a.1,fun e => a.2 ((turned_tip_zero ut).mp e)⟩))⟩
  · apply Or.inr
    refine ⟨fun eq => ne (turned_col_inj ul vl eq),fun eq => u0 ((turned_tip_zero ut).mp eq),
      fun eq => v0 ((turned_tip_zero vt).mp eq),?_⟩
    rcases w with ⟨jc,tc⟩|⟨jc,tc⟩|⟨last,z,s⟩|⟨last,z,s⟩
    · simpa only [tc] using turn_ordinary_forward (m:=m) (h:=h) jc v0
    · apply wires_flip
      simpa only [←tc] using turn_ordinary_forward (m:=m) (h:=h) jc u0
    · exact turn_seam_forward hh last z u0 s
    · exact wires_flip (turn_seam_forward hh last z v0 s)

#print axioms turn_inj
#print axioms turn_adj
end LongCyclePartite.FlowerBase
