import TwinRelayPaths

namespace LongCyclePartite.TwinTransfer

variable {r s : Nat} (D : Base r s)

def relayLeafPart (b : Bool) : Fin 3 := if b then 2 else 1

theorem relayRoot_color (b : Bool) : color D (relayRoot D b)=relayLeafPart b := by
  cases b <;> simp [relayRoot,color,relayLeafPart,rootOne_special D]

def supportPoint (u : Fin 3) : Point r s :=
  if u=0 then .mid (rootZero D) else if u=1 then .relayOne else .relayTwo

theorem support_distinct {u v : Fin 3} (e : supportPoint D u=supportPoint D v) : u=v := by
  rcases LongCyclePartite.Twin20.three_cases u with rfl|rfl|rfl <;>
    rcases LongCyclePartite.Twin20.three_cases v with rfl|rfl|rfl <;> simp [supportPoint] at e ⊢

theorem support_other_color (u : Fin 3) : color D (supportPoint D u)≠u := by
  rcases LongCyclePartite.Twin20.three_cases u with rfl|rfl|rfl <;>
    simp [supportPoint,color,rootZero_special D] <;> decide

theorem relay_to_leaf_target (P : Paths D) {b : Bool} {v : Point r s}
    (cross : color D v≠relayLeafPart b) (near : relay b≠v) :
    longPath (adj D) (2*r-1) (relay b) v := by
  rcases all_point_stratify v with (⟨x,rfl⟩|vm)|⟨t,rfl⟩
  · have p := clean_reverse D (clean_old_to_mid D P (x:=x) (relay_root_mid D b))
    exact path_weaken (by have := D.fewOld; omega) (clean_prepend_relay D p)
  · have nr : relayRoot D b≠v := fun e => cross ((congrArg (color D) e).symm.trans (relayRoot_color D b))
    exact path_weaken (by have := D.fewOld; omega)
      (clean_prepend_relay D (clean_mid_pair D P (relay_root_mid D b) vm nr))
  · have ne : b≠t := fun e => near (congrArg relay e)
    exact path_weaken (by omega) (relays_long D P ne)

theorem all_leaf_paths (P : Paths D) (u : Fin 3) {v : Point r s}
    (diff : color D v≠u) (ne : supportPoint D u≠v) :
    longPath (adj D) (2*r-1) (supportPoint D u) v := by
  rcases LongCyclePartite.Twin20.three_cases u with rfl|rfl|rfl
  · have m : Mid v := by
      cases v <;> simp_all [Mid,color]
    exact clean_forget D (clean_mid_pair D P trivial m (by simpa [supportPoint] using ne))
  · exact relay_to_leaf_target D P (b:=false) diff (by simpa [supportPoint,relay] using ne)
  · exact relay_to_leaf_target D P (b:=true) diff (by simpa [supportPoint,relay] using ne)

private theorem ordinary_root_to_relay (P : Paths D) (b : Bool) :
    longPath (adj D) (2*r) (Point.mid (rootZero D)) (relay b) := by
  have nr : relayRoot D b≠Point.mid (rootZero D) := by
    cases b <;> intro e
    · exact rootZero_one D (Point.mid.inj e).symm
    · exact rootZero_special D (Point.mid.inj e).symm
  have p := clean_mid_pair D P (relay_root_mid D b) (show Mid (Point.mid (rootZero D)) from trivial) nr
  exact path_reverse (adj_sym D) (path_weaken (by have := D.fewOld; omega) (clean_prepend_relay D p))

theorem all_support_paths (P : Paths D) {c d : Fin 3} (ne : c≠d) :
    longPath (adj D) (2*r-2) (supportPoint D c) (supportPoint D d) := by
  rcases LongCyclePartite.Twin20.three_cases c with rfl|rfl|rfl <;>
    rcases LongCyclePartite.Twin20.three_cases d with rfl|rfl|rfl
  · exact False.elim (ne rfl)
  · exact path_weaken (by omega) (ordinary_root_to_relay D P false)
  · exact path_weaken (by omega) (ordinary_root_to_relay D P true)
  · exact path_reverse (adj_sym D) (path_weaken (by omega) (ordinary_root_to_relay D P false))
  · exact False.elim (ne rfl)
  · exact path_weaken (by omega) (relays_long D P (b:=false) (d:=true) (by decide))
  · exact path_reverse (adj_sym D) (path_weaken (by omega) (ordinary_root_to_relay D P true))
  · exact path_weaken (by omega) (relays_long D P (b:=true) (d:=false) (by decide))
  · exact False.elim (ne rfl)

theorem color_partite {x y : Point r s} (e : adj D x y) : color D x≠color D y := by
  cases x <;> cases y <;> simp [adj] at e
  all_goals simp [color] <;> split <;> decide

#print axioms all_leaf_paths
#print axioms all_support_paths
end LongCyclePartite.TwinTransfer