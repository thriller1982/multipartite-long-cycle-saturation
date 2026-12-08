import FlowerGapPatch
import FlowerInsertPath

namespace LongCyclePartite.FlowerBase

private theorem forward_trace {m gap : Nat} (hg : gap+1<m) {active : Fin 3→Prop}
    (P : GapPatch active) {i : Fin 3} (ac : active i) :
    chain (modelAdj (m+4)) (shiftPoint gap (cutLeft hg i)::
      ((P.trace i).map (insertPoint gap hg)++[shiftPoint gap (cutRight hg i)])) := by
  obtain ⟨_,ch,h,t⟩ := P.paths i ac
  have middle := chain_map (R:=modelAdj (m+4)) (insertPoint gap hg) (fun e => four_strip_adjacent hg e) _ ch
  have mh : ((P.trace i).map (insertPoint gap hg)).head?=some (insertPoint gap hg (FlowerPump.tipAt 0 i)) :=
    by simpa [List.head?_map,h]
  have mt : ((P.trace i).map (insertPoint gap hg)).getLast?=some (insertPoint gap hg (FlowerPump.tipAt 3 i)) :=
    by simpa [List.getLast?_map,t]
  have both := chain_append_one middle mt (gap_end_edge hg i)
  have f : (((P.trace i).map (insertPoint gap hg))++[shiftPoint gap (cutRight hg i)]).head?=
      some (insertPoint gap hg (FlowerPump.tipAt 0 i)) := by
    cases e : P.trace i with
    | nil => simp [e] at h
    | cons a t => simpa [e] using mh
  exact chain_prepend both f (gap_start_edge hg i)

theorem gap_insert_wired {m gap : Nat} (hm : 5≤m) (hg : gap+1<m) {active : Fin 3→Prop}
    (P : GapPatch active) {x y : Fin (4*m)} (allowed : gapAllowed gap active x y) :
    chain (modelAdj (m+4)) (shiftPoint gap x::(gapInserted hg P x y++[shiftPoint gap y])) := by
  classical
  by_cases cross : crossAt gap x.val y.val
  · have ac := allowed.2 cross
    have e := crossing_lanes hm hg allowed.1 cross
    let i := laneOf x
    have forward := forward_trace hg P ac
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · have l : x.val/4=gap := by
        have h := congrArg (fun z : Fin (4*m) => z.val/4) a
        change x.val/4=(4*gap+i.val+1)/4 at h
        have := i.isLt
        omega
      have m : gapInserted hg P x y=(P.trace i).map (insertPoint gap hg) := by
        simp [gapInserted,cross,l,i]
      rw [m,a,b]
      exact forward
    · have l : x.val/4≠gap := by
        have h := congrArg (fun z : Fin (4*m) => z.val/4) a
        change x.val/4=(4*(gap+1)+i.val+1)/4 at h
        have := i.isLt
        omega
      have m : gapInserted hg P x y=((P.trace i).map (insertPoint gap hg)).reverse := by
        simp [gapInserted,cross,l,i]
      rw [m,a,b]
      have r := chain_reverse (fun {u v} e => adjacent_model_symm e) _ forward
      simpa [List.reverse_cons,List.reverse_append,List.append_assoc] using r
  · have e := unaffected_adjacent hg allowed.1 cross
    simpa [gapInserted,cross,chain] using e

theorem splice_route_raw {m gap : Nat} (hm : 5≤m) (hg : gap+1<m)
    {active : Fin 3→Prop} (P : GapPatch active)
    {p : List (Fin (4*m))} {x y : Fin (4*m)} (nd : p.Nodup)
    (c : chain (gapAllowed gap active) p) (h : p.head?=some x) (t : p.getLast?=some y) :
    longPath (modelAdj (m+4)) (p.length+InsertPath.inserted (gapInserted hg P) p)
      (shiftPoint gap x) (shiftPoint gap y) := by
  apply InsertPath.expand_valid_path (shiftPoint gap) (gapInserted hg P)
    (shiftPoint_inj gap) (gap_insert_nodup hg P)
    (fun e z => gap_insert_away hg P z) (gap_insert_sep hm hg P) (gap_insert_wired hm hg P) nd c h t

noncomputable def countLane {m : Nat} (gap : Nat) (i : Fin 3) : List (Fin (4*m)) → Nat
  | [] => 0
  | [_] => 0
  | x::y::q =>
    letI : Decidable (crossAt gap x.val y.val) := Classical.propDecidable _
    (if crossAt gap x.val y.val ∧ laneOf x=i then 1 else 0)+countLane gap i (y::q)

theorem single_insert_count {m gap : Nat} (hg : gap+1<m)
    {a b c : Fin 3} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    {p : List (Fin (4*m))} (ch : chain (gapAllowed gap (fun x => x=a)) p) :
    InsertPath.inserted (gapInserted hg (singleLanePatch ab ac bc)) p=16*countLane gap a p := by
  classical
  induction p with
  | nil => rfl
  | cons x q ih =>
    cases q with
    | nil => rfl
    | cons y q =>
      simp only [InsertPath.inserted,countLane]
      have h := ih ch.2
      rw [gap_inserted_length]
      by_cases yes : crossAt gap x.val y.val
      · have m := ch.1.2 yes
        simp [yes,m,singleLane_length] at h ⊢
        omega
      · simp [yes,h]

theorem dual_insert_count {m gap : Nat} (hg : gap+1<m)
    {a b c : Fin 3} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    {p : List (Fin (4*m))} (ch : chain (gapAllowed gap (fun x => x=a ∨ x=b)) p) :
    InsertPath.inserted (gapInserted hg (dualLanePatch ab ac bc)) p=
      12*countLane gap a p+4*countLane gap b p := by
  classical
  induction p with
  | nil => rfl
  | cons x q ih =>
    cases q with
    | nil => rfl
    | cons y q =>
      simp only [InsertPath.inserted,countLane]
      have h := ih ch.2
      rw [gap_inserted_length]
      by_cases yes : crossAt gap x.val y.val
      · rcases ch.1.2 yes with p|p
        · simp [yes,p,ab,dualLane_first_length] at h ⊢
          omega
        · simp [yes,p,Ne.symm ab,dualLane_second_length] at h ⊢
          omega
      · simp [yes,h]

#print axioms splice_route_raw
#print axioms single_insert_count
#print axioms dual_insert_count
end LongCyclePartite.FlowerBase