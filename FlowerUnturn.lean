import FlowerTurn

namespace LongCyclePartite.FlowerBase

def flipTips {m : Nat} (x : Fin (4*m)) : Fin (4*m) :=
  cell (x.val/4) (twistTip (x.val%4)) (by have := x.isLt; omega) (twist_lt (Nat.mod_lt _ (by decide)))

@[simp] theorem flip_col {m : Nat} (x : Fin (4*m)) : (flipTips x).val/4=x.val/4 := cell_col _ _
@[simp] theorem flip_tip {m : Nat} (x : Fin (4*m)) :
    (flipTips x).val%4=twistTip (x.val%4) := cell_tip _ _

theorem flip_invol {m : Nat} (x : Fin (4*m)) : flipTips (flipTips x)=x :=
  coordinates_ext (by simp) (by simp [twist_twice (Nat.mod_lt _ (by decide))])

private theorem swing_twist {s t : Nat} (ss : s≠0) (ts : t≠0) (w : swing s=t) :
    swing (twistTip s)=twistTip t := by
  simp [twistTip,ss,ts,w]

theorem flip_adj {m : Nat} {u v : Fin (4*m)} (e : modelAdj m u v) : modelAdj m (flipTips u) (flipTips v) := by
  change FlowerCertificates.adjacent m _ _=true at e ⊢
  rw [adjacent_coordinate_iff] at e ⊢
  simp only [flip_col,flip_tip]
  have ut : u.val%4<4 := Nat.mod_lt _ (by decide)
  have vt : v.val%4<4 := Nat.mod_lt _ (by decide)
  rcases e with ⟨col,s⟩|⟨col,us,vs,w⟩
  · exact Or.inl ⟨col,s.elim
      (fun p => Or.inl ⟨(twist_zero_iff ut).mpr p.1,fun e => p.2 ((twist_zero_iff vt).mp e)⟩)
      (fun p => Or.inr ⟨(twist_zero_iff vt).mpr p.1,fun e => p.2 ((twist_zero_iff ut).mp e)⟩)⟩
  · refine Or.inr ⟨col,fun e => us ((twist_zero_iff ut).mp e),fun e => vs ((twist_zero_iff vt).mp e),?_⟩
    rcases w with ⟨q,r⟩|⟨q,r⟩|⟨q,z,r⟩|⟨q,z,r⟩
    · exact Or.inl ⟨q,congrArg twistTip r⟩
    · exact Or.inr (Or.inl ⟨q,congrArg twistTip r⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨q,z,swing_twist us vs r⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨q,z,swing_twist vs us r⟩))

theorem turn_zero {m : Nat} (hm : 0<m) (x : Fin (4*m)) : turn 0 hm x=x := by
  have j : ¬m≤x.val/4 := by have := x.isLt; omega
  apply coordinates_ext <;> simp [turnedCol,turnedTip,j]

theorem turn_comp_flip {m h : Nat} (hh : h<m) (nz : 0<h) (x : Fin (4*m)) :
    turn (m-h) (by omega) (turn h hh x)=flipTips x := by
  have j : x.val/4<m := by have := x.isLt; omega
  have ut : x.val%4<4 := Nat.mod_lt _ (by decide)
  by_cases a : m≤x.val/4+h
  · have b : ¬m≤x.val/4+h-m+(m-h) := by omega
    apply coordinates_ext
    · simp [turnedCol,a,b]; omega
    · simp only [turn_tip,turn_col,flip_tip,turnedCol,turnedTip,if_pos a,if_neg b]
  · have b : m≤x.val/4+h+(m-h) := by omega
    apply coordinates_ext
    · simp [turnedCol,a,b]; omega
    · simp only [turn_tip,turn_col,flip_tip,turnedCol,turnedTip,if_pos b,if_neg a]

def unturn {m : Nat} (h : Nat) (hh : h<m) (x : Fin (4*m)) : Fin (4*m) :=
  if nz : h=0 then x else flipTips (turn (m-h) (by omega) x)

theorem unturn_turn {m h : Nat} (hh : h<m) (x : Fin (4*m)) :
    unturn h hh (turn h hh x)=x := by
  unfold unturn
  split
  · rename_i hz
    subst h
    exact turn_zero hh x
  · rename_i hz
    rw [turn_comp_flip hh (by omega),flip_invol]

theorem turn_unturn {m h : Nat} (hh : h<m) (x : Fin (4*m)) :
    turn h hh (unturn h hh x)=x := by
  have inj {x y : Fin (4*m)} (e : unturn h hh x=unturn h hh y) : x=y := by
    unfold unturn at e
    by_cases hz : h=0
    · simpa [hz] using e
    · simp [hz] at e
      exact turn_inj (h:=m-h) (by omega) (by
        have f := congrArg flipTips e
        simpa only [flip_invol] using f)
  exact inj (unturn_turn hh (unturn h hh x))

theorem unturn_adj {m h : Nat} (hh : h<m) {u v : Fin (4*m)} (e : modelAdj m u v) :
    modelAdj m (unturn h hh u) (unturn h hh v) := by
  unfold unturn
  by_cases hz : h=0
  · simpa [hz] using e
  · simpa [hz] using flip_adj (turn_adj (h:=m-h) (by omega) e)

#print axioms turn_unturn
#print axioms unturn_adj
end LongCyclePartite.FlowerBase
