import ResidueGapPaths

namespace LongCyclePartite.TwinTransfer.ResidueGap


variable {r s : Nat} (D : Base r s)

theorem clean_mid_pair (P : GapPaths D) {u v : Point r s} (um : Mid u) (vm : Mid v) (ne : u≠v) :
    Clean D (2*r-3) u v := by
  cases u <;> cases v <;> simp [Mid] at um vm
  · rename_i i j
    exact clean_base_mids D P (fun e => ne (congrArg Point.mid e))
  · rename_i i
    by_cases h : i=special D
    · subst i; exact clean_special_twin D P
    · have p := clean_special_base D P true h
      rw [show midLabel D true (special D)=Point.twin from by simp [midLabel]] at p
      exact clean_weaken D (by omega) (clean_reverse D p)
  · rename_i i
    by_cases h : i=special D
    · subst i; exact clean_reverse D (clean_special_twin D P)
    · have p := clean_special_base D P true h
      rw [show midLabel D true (special D)=Point.twin from by simp [midLabel]] at p
      exact clean_weaken D (by omega) p
  · exact False.elim (ne rfl)

theorem clean_old_to_mid (P : GapPaths D) {x : Fin r} {v : Point r s} (m : Mid v) :
    Clean D (2*r-4) (.old x) v := by
  cases v <;> simp [Mid] at m
  · rename_i i
    simpa [midLabel] using clean_old_any D P false i x
  · have a := clean_old_any D P true (special D) x
    simpa [midLabel] using a

theorem clean_core_cross_missing (P : GapPaths D) {u v : Point r s}
    (un : (∃ x, u=.old x) ∨ Mid u) (vn : (∃ y, v=.old y) ∨ Mid v)
    (diff : color D u≠color D v) (miss : ¬adj D u v) : Clean D (2*r-2) u v := by
  rcases un with ⟨x,rfl⟩|uM <;> rcases vn with ⟨y,rfl⟩|vM
  · exact False.elim (diff rfl)
  · cases v <;> simp [Mid] at vM
    · rename_i i
      simpa [midLabel] using (clean_old_far D P false (i:=i) (x:=x) miss)
    · have h := clean_old_far D P true (i:=special D) (x:=x) miss
      simpa [midLabel] using h
  · cases u <;> simp [Mid] at uM
    · rename_i i
      have h := clean_old_far D P false (i:=i) (x:=y) miss
      exact clean_reverse D (by simpa [midLabel] using h)
    · have h := clean_old_far D P true (i:=special D) (x:=y) miss
      exact clean_reverse D (by simpa [midLabel] using h)
  · cases u <;> cases v <;> simp [Mid] at uM vM
    · rename_i i j
      by_cases ei : i=special D <;> by_cases ej : j=special D
      · have d : color D (.mid i)=color D (.mid j) := by simp [color,ei,ej]
        exact False.elim (diff d)
      · subst i
        simpa [midLabel] using clean_special_base D P false ej
      · subst j
        have h := clean_special_base D P false ei
        exact clean_reverse D (by simpa [midLabel] using h)
      · have d : color D (.mid i)=color D (.mid j) := by simp [color,ei,ej]
        exact False.elim (diff d)
    · rename_i i
      have ne : i≠special D := fun h => diff (by simp [color,h])
      have a := clean_special_base D P true ne
      exact clean_reverse D (by simpa [midLabel] using a)
    · rename_i i
      have ne : i≠special D := fun h => diff (by simp [color,h])
      simpa [midLabel] using clean_special_base D P true ne
    · exact False.elim (diff rfl)

theorem relays_long {b d : Bool} (P : GapPaths D) (ne : b≠d) :
    longPath (adj D) (2*r-1) (relay b) (relay d) := by
  have rootNe : relayRoot D b≠relayRoot D d := by
    cases b <;> cases d <;> intro e
    · exact ne rfl
    · exact rootOne_special D (Point.mid.inj e)
    · exact rootOne_special D (Point.mid.inj e).symm
    · exact ne rfl
  obtain ⟨p,nd,c,h,t,lo,p₁,p₂⟩ := clean_mid_pair D P (relay_root_mid D b) (relay_root_mid D d) rootNe
  have ub : relay b∉p := by cases b <;> assumption
  have ud : relay d∉p := by cases d <;> assumption
  have nb : (relay b : Point r s)≠relay d := by cases b <;> cases d <;> simp [relay] at ne ⊢
  let L := p++[relay d]
  have no : relay b∉L := by simp [L,ub,nb]
  have nn : L.Nodup := Alternating.nodup_add_last p _ ud nd
  have ch : chain (adj D) L := chain_append_one c t (adj_sym D (relay_edge D d))
  have hd : L.head?=some (relayRoot D b) := by cases p <;> simp_all [L]
  have tl : L.getLast?=some (relay d) := by simp [L,List.getLast?_append]
  exact ⟨relay b::L,List.nodup_cons.mpr ⟨no,nn⟩,chain_prepend ch hd (relay_edge D b),rfl,
    by rw [List.getLast?_cons,tl]; rfl,by simp [L]; omega⟩

private theorem color_relay {b : Bool} : color D (relay b)=0 := by cases b <;> rfl

theorem all_missing (P : GapPaths D) {u v : Point r s} (diff : color D u≠color D v)
    (miss : ¬adj D u v) : longPath (adj D) (2*r-2) u v := by
  have involves : ∀ {i b : Point r s}, (∃ x, i=.old x) ∨ Mid i →
      ∀ t, b=relay t → color D i≠color D b → ¬adj D i b → longPath (adj D) (2*r-2) i b := by
    intro i b ii t eb cd ne
    subst b
    have m : Mid i := ii.resolve_left (by rintro ⟨x,rfl⟩; exact cd (color_relay D).symm)
    have root : relayRoot D t≠i := fun g => ne (g ▸ adj_sym D (relay_edge D t))
    have p := clean_mid_pair D P (relay_root_mid D t) m root
    exact path_reverse (adj_sym D) (path_weaken (by have := D.fewOld; omega) (clean_prepend_relay D p))
  rcases all_point_stratify u with a|⟨b,rfl⟩ <;> rcases all_point_stratify v with d|⟨c,rfl⟩
  · exact clean_forget D (clean_core_cross_missing D P a d diff miss)
  · exact involves a c rfl diff miss
  · exact path_reverse (adj_sym D) (involves d b rfl diff.symm (fun e => miss (adj_sym D e)))
  · exact False.elim (diff ((color_relay D).trans (color_relay D).symm))

#print axioms all_missing
#print axioms relays_long
end LongCyclePartite.TwinTransfer.ResidueGap
