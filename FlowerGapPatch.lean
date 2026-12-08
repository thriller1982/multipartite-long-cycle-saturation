import FlowerGapEnds

namespace LongCyclePartite.FlowerBase

structure GapPatch (active : Fin 3 → Prop) where
  trace : Fin 3 → List (Fin 16)
  paths : ∀ i, active i → (trace i).Nodup ∧ chain FlowerPump.stripFourAdj (trace i) ∧
    (trace i).head?=some (FlowerPump.tipAt 0 i) ∧ (trace i).getLast?=some (FlowerPump.tipAt 3 i)
  separate : ∀ i j, active i → active j → i≠j → ∀ w∈trace i, w∉trace j

def singleLanePatch {a b c : Fin 3} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    GapPatch (fun i => i=a) where
  trace _ := FlowerPump.oneFour a b c
  paths i h := by
    subst i
    exact ⟨(FlowerPump.one_four_route a b c ab ac bc).1,
      (FlowerPump.one_four_route a b c ab ac bc).2.1,
      (FlowerPump.one_four_route a b c ab ac bc).2.2.1,
      (FlowerPump.one_four_route a b c ab ac bc).2.2.2.1⟩
  separate := fun i j ip jp ne _ _ _ => ne (ip.trans jp.symm)

def dualLanePatch {a b c : Fin 3} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    GapPatch (fun i => i=a ∨ i=b) where
  trace i := if i=a then FlowerPump.twoFourMain a c else FlowerPump.twoFourPlain b
  paths i h := by
    have rows := FlowerPump.two_four_routes a b c ab ac bc
    rcases h with rfl|rfl
    · simpa [rows.2.1,rows.2.2.2.1,rows.2.2.2.2.1] using (List.pairwise_append.mp rows.1).1
    · simpa [Ne.symm ab,rows.2.2.1,rows.2.2.2.2.2.1,rows.2.2.2.2.2.2.1] using
        (List.pairwise_append.mp rows.1).2.1
  separate := by
    intro i j im jm ne w wm cm
    have rows := (List.pairwise_append.mp (FlowerPump.two_four_routes a b c ab ac bc).1).2.2
    rcases im with rfl|rfl <;> rcases jm with rfl|rfl
    · exact ne rfl
    · exact rows w (by simpa using wm) w (by simpa [Ne.symm ab] using cm) rfl
    · exact rows w (by simpa using cm) w (by simpa [Ne.symm ab] using wm) rfl
    · exact ne rfl

theorem singleLane_length {a b c : Fin 3} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ((singleLanePatch ab ac bc).trace a).length=16 := rfl
theorem dualLane_first_length {a b c : Fin 3} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ((dualLanePatch ab ac bc).trace a).length=12 := by simp [dualLanePatch,FlowerPump.twoFourMain]
theorem dualLane_second_length {a b c : Fin 3} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ((dualLanePatch ab ac bc).trace b).length=4 := by simp [dualLanePatch,Ne.symm ab,FlowerPump.twoFourPlain]

def modelAdj (m : Nat) (a b : Fin (4*m)) : Prop :=
  FlowerCertificates.adjacent m a.val b.val=true

instance (gap x y : Nat) : Decidable (crossAt gap x y) := by
  unfold crossAt
  infer_instance

noncomputable def gapInserted {m gap : Nat} (hg : gap+1<m) {active : Fin 3→Prop}
    (P : GapPatch active) (x y : Fin (4*m)) : List (Fin (4*(m+4))) := by
  classical
  exact if crossAt gap x.val y.val then
    let l := (P.trace (laneOf x)).map (insertPoint gap hg)
    if x.val/4=gap then l else l.reverse
  else []

def gapAllowed {m : Nat} (gap : Nat) (active : Fin 3→Prop)
    (x y : Fin (4*m)) : Prop :=
  modelAdj m x y ∧ (crossAt gap x.val y.val → active (laneOf x))

theorem gap_inserted_length {m gap : Nat} (hg : gap+1<m) {active : Fin 3→Prop}
    (P : GapPatch active) {x y : Fin (4*m)} :
    (gapInserted hg P x y).length =
      if crossAt gap x.val y.val then (P.trace (laneOf x)).length else 0 := by
  classical
  unfold gapInserted
  split
  · simp
    split <;> simp
  · rfl

private theorem traced_mem {m gap : Nat} (hg : gap+1<m) {active : Fin 3→Prop}
    (P : GapPatch active) {x y : Fin (4*m)} {w : Fin (4*(m+4))}
    (m : w∈gapInserted hg P x y) :
    crossAt gap x.val y.val ∧ ∃ t∈P.trace (laneOf x), insertPoint gap hg t=w := by
  classical
  unfold gapInserted at m
  split at m
  · rename_i h
    refine ⟨h,?_⟩
    split at m
    · exact List.mem_map.mp m
    · exact List.mem_map.mp (List.mem_reverse.mp m)
  · cases m

theorem gap_insert_nodup {m gap : Nat} (hg : gap+1<m) {active : Fin 3→Prop}
    (P : GapPatch active) {x y : Fin (4*m)} (a : gapAllowed gap active x y) :
    (gapInserted hg P x y).Nodup := by
  classical
  unfold gapInserted
  split
  · rename_i e
    have nd := EdgeLists.map_nd (insertPoint gap hg) (insertPoint_inj hg) (P.paths _ (a.2 e)).1
    split
    · exact nd
    · exact List.pairwise_reverse.mpr (nd.imp Ne.symm)
  · simp

theorem gap_insert_away {m gap : Nat} (hg : gap+1<m) {active : Fin 3→Prop}
    (P : GapPatch active) {x y : Fin (4*m)}
    (z : Fin (4*m)) : shiftPoint gap z∉gapInserted hg P x y := by
  intro m
  obtain ⟨_,u,_,e⟩ := traced_mem hg P m
  exact inserted_fresh hg z u e.symm

theorem gap_insert_sep {m gap : Nat} (hm : 5≤m) (hg : gap+1<m) {active : Fin 3→Prop}
    (P : GapPatch active) {x y a b : Fin (4*m)} (ex : gapAllowed gap active x y) (ea : gapAllowed gap active a b)
    (neq : ¬((x=a ∧ y=b) ∨ (x=b ∧ y=a))) :
    ∀ w∈gapInserted hg P x y, w∉gapInserted hg P a b := by
  intro w wm wM
  obtain ⟨cx,t,tm,tw⟩ := traced_mem hg P wm
  obtain ⟨ca,u,um,uw⟩ := traced_mem hg P wM
  have lane : laneOf x≠laneOf a :=
    fun e => neq (crossing_same_lane hm hg ex.1 ea.1 cx ca e)
  have not := P.separate (laneOf x) (laneOf a) (ex.2 cx) (ea.2 ca) lane t tm
  exact not ((insertPoint_inj hg (tw.trans uw.symm)).symm ▸ um)

#print axioms gap_insert_sep
end LongCyclePartite.FlowerBase