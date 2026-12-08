import ResidueGapRelays

namespace LongCyclePartite.TwinTransfer.ResidueGap

variable {r s : Nat} (D : Base r s)

theorem relay_to_leaf_target (P : GapPaths D) {b : Bool} {v : Point r s}
    (cross : color D v≠relayLeafPart b) (near : relay b≠v) :
    longPath (adj D) (2*r-3) (relay b) v := by
  rcases all_point_stratify v with (⟨x,rfl⟩|vm)|⟨t,rfl⟩
  · have p := clean_reverse D (clean_old_to_mid D P (x:=x) (relay_root_mid D b))
    exact path_weaken (by have := D.fewOld; omega) (clean_prepend_relay D p)
  · have nr : relayRoot D b≠v := fun e => cross ((congrArg (color D) e).symm.trans (relayRoot_color D b))
    exact path_weaken (by have := D.fewOld; omega)
      (clean_prepend_relay D (clean_mid_pair D P (relay_root_mid D b) vm nr))
  · have ne : b≠t := fun e => near (congrArg relay e)
    exact path_weaken (by omega) (relays_long D P ne)

theorem all_leaf_paths (P : GapPaths D) (u : Fin 3) {v : Point r s}
    (diff : color D v≠u) (ne : supportPoint D u≠v) :
    longPath (adj D) (2*r-3) (supportPoint D u) v := by
  rcases LongCyclePartite.Twin20.three_cases u with rfl|rfl|rfl
  · have m : Mid v := by
      cases v <;> simp_all [Mid,color]
    exact clean_forget D (clean_mid_pair D P trivial m (by simpa [supportPoint] using ne))
  · exact relay_to_leaf_target D P (b:=false) diff (by simpa [supportPoint,relay] using ne)
  · exact relay_to_leaf_target D P (b:=true) diff (by simpa [supportPoint,relay] using ne)

private theorem ordinary_root_to_relay (P : GapPaths D) (b : Bool) :
    longPath (adj D) (2*r-2) (Point.mid (rootZero D)) (relay b) := by
  have nr : relayRoot D b≠Point.mid (rootZero D) := by
    cases b <;> intro e
    · exact rootZero_one D (Point.mid.inj e).symm
    · exact rootZero_special D (Point.mid.inj e).symm
  have p := clean_mid_pair D P (relay_root_mid D b) (show Mid (Point.mid (rootZero D)) from trivial) nr
  exact path_reverse (adj_sym D) (path_weaken (by have := D.fewOld; omega) (clean_prepend_relay D p))

theorem all_support_paths (P : GapPaths D) {c d : Fin 3} (ne : c≠d) :
    longPath (adj D) (2*r-4) (supportPoint D c) (supportPoint D d) := by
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

#print axioms all_leaf_paths
#print axioms all_support_paths
end LongCyclePartite.TwinTransfer.ResidueGap
