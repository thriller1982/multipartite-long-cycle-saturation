import FlowerCutCounting

namespace LongCyclePartite.FlowerBase

open LowerPath (EdgeEq)

def avoidPairs {V : Type} (marks : List (V×V)) (x y : V) : Prop :=
  ∀ e∈marks, ¬EdgeEq x y e

def mappedPairs {V W : Type} (f : V→W) (p : List (V×V)) : List (W×W) :=
  p.map fun e => (f e.1,f e.2)

private theorem pushed_avoid {V W : Type} (f : V→W) (inj : ∀ {i j}, f i=f j → i=j)
    {p : List (V×V)} {x y : V} (good : avoidPairs p x y) :
    avoidPairs (mappedPairs f p) (f x) (f y) := by
  intro t m eq
  obtain ⟨e,em,rfl⟩ := List.mem_map.mp m
  apply good e em
  rcases eq with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨inj a,inj b⟩
  · exact Or.inr ⟨inj a,inj b⟩

private theorem fresh_first_avoid {V W : Type} (f : V→W) {p : List (V×V)}
    {x y : W} (fresh : ∀ a, f a≠x) : avoidPairs (mappedPairs f p) x y := by
  intro t m eq
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  exact eq.elim (fun h => fresh _ h.1.symm) (fun h => fresh _ h.1.symm)

private theorem fresh_last_avoid {V W : Type} (f : V→W) {p : List (V×V)}
    {x y : W} (fresh : ∀ a, f a≠y) : avoidPairs (mappedPairs f p) x y := by
  intro t m eq
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  exact eq.elim (fun h => fresh _ h.2.symm) (fun h => fresh _ h.2.symm)

theorem chain_from_steps {V : Type} {R : V→V→Prop} (l : List V)
    (has : ∀ e∈InsertPath.steps l,R e.1 e.2) : chain R l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      exact ⟨has (a,b) (by simp [InsertPath.steps]),
        ih (fun e em => has e (List.mem_cons_of_mem _ em))⟩

private theorem step_first_in_prefix {V : Type} {l : List V} {v : V} {e : V×V}
    (h : e∈InsertPath.steps (l++[v])) : e.1∈l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    cases t with
    | nil =>
      rcases List.mem_cons.mp h with rfl|m
      · simp
      · cases m
    | cons b t =>
      rcases List.mem_cons.mp h with rfl|m
      · simp
      · exact List.mem_cons_of_mem _ (ih m)

private theorem any_step_of_nonempty_middle {V : Type} {mid : List V} {u v : V} {e : V×V}
    (non : mid≠[]) (h : e∈InsertPath.steps (u::(mid++[v]))) : e.1∈mid ∨ e.2∈mid := by
  cases mid with
  | nil => exact False.elim (non rfl)
  | cons a r =>
    rcases List.mem_cons.mp h with rfl|m
    · exact Or.inr (by simp)
    · exact Or.inl (step_first_in_prefix m)

theorem gap_insert_marked_local {m gap : Nat} (hm : 5≤m) (hg : gap+1<m)
    {active : Fin 3→Prop} (P : GapPatch active) {marks : List (Fin (4*m)×Fin (4*m))}
    {x y : Fin (4*m)} (allowed : gapAllowed gap active x y) (clear : avoidPairs marks x y) :
    chain (fun a b => modelAdj (m+4) a b ∧ avoidPairs (mappedPairs (shiftPoint gap) marks) a b)
      (shiftPoint gap x::(gapInserted hg P x y++[shiftPoint gap y])) := by
  classical
  by_cases cut : crossAt gap x.val y.val
  · let mid := gapInserted hg P x y
    have non : mid≠[] := by
      intro empty
      have l := gap_inserted_length hg P (x:=x) (y:=y)
      change mid.length=_ at l
      rw [empty,if_pos cut] at l
      have f := (P.paths _ (allowed.2 cut)).2.2.1
      cases z : P.trace (laneOf x) with
      | nil => simp [z] at f
      | cons a r => simp [z] at l
    have c := gap_insert_wired hm hg P allowed
    apply chain_from_steps
    intro e em
    refine ⟨InsertPath.steps_chain c em,?_⟩
    have touch := any_step_of_nonempty_middle non em
    rcases touch with h|h
    · exact fresh_first_avoid (shiftPoint gap) (fun v n => gap_insert_away hg P v (n.symm ▸ h))
    · exact fresh_last_avoid (shiftPoint gap) (fun v n => gap_insert_away hg P v (n.symm ▸ h))
  · have c := unaffected_adjacent hg allowed.1 cut
    have w := pushed_avoid (shiftPoint gap) (shiftPoint_inj gap) clear
    exact (by simpa [gapInserted,cut,chain] using (show _ ∧ _ from ⟨c,w⟩))

theorem splice_route_marked {m gap : Nat} (hm : 5≤m) (hg : gap+1<m)
    {active : Fin 3→Prop} (P : GapPatch active) {marks : List (Fin (4*m)×Fin (4*m))}
    {p : List (Fin (4*m))} {x y : Fin (4*m)} (nd : p.Nodup)
    (c : chain (fun a b => gapAllowed gap active a b ∧ avoidPairs marks a b) p)
    (h : p.head?=some x) (t : p.getLast?=some y) :
    longPath (fun a b => modelAdj (m+4) a b ∧ avoidPairs (mappedPairs (shiftPoint gap) marks) a b)
      (p.length+InsertPath.inserted (gapInserted hg P) p) (shiftPoint gap x) (shiftPoint gap y) := by
  apply InsertPath.expand_valid_path (shiftPoint gap) (gapInserted hg P)
    (shiftPoint_inj gap) (fun e => gap_insert_nodup hg P e.1)
    (fun _ z => gap_insert_away hg P z)
    (fun a b => gap_insert_sep hm hg P a.1 b.1)
    (fun a => gap_insert_marked_local hm hg P a.1 a.2) nd c h t

theorem splice_single_sixteen {m gap : Nat} (hm : 5≤m) (hg : gap+1<m)
    {a b d : Fin 3} (ab : a≠b) (ad : a≠d) (bd : b≠d)
    {marks : List (Fin (4*m)×Fin (4*m))} {p : List (Fin (4*m))} {x y : Fin (4*m)}
    (nd : p.Nodup) (c : chain (fun x y => gapAllowed gap (fun x => x=a) x y ∧ avoidPairs marks x y) p)
    (used : countLane gap a p=1) (h : p.head?=some x) (t : p.getLast?=some y) :
    longPath (fun a b => modelAdj (m+4) a b ∧ avoidPairs (mappedPairs (shiftPoint gap) marks) a b)
      (p.length+16) (shiftPoint gap x) (shiftPoint gap y) := by
  have expanded := splice_route_marked hm hg (singleLanePatch ab ad bd) nd c h t
  rwa [single_insert_count hg ab ad bd (chain_mono (fun e => e.1) _ c),used,Nat.mul_one] at expanded

theorem splice_two_sixteen {m gap : Nat} (hm : 5≤m) (hg : gap+1<m)
    {a b d : Fin 3} (ab : a≠b) (ad : a≠d) (bd : b≠d)
    {marks : List (Fin (4*m)×Fin (4*m))} {p : List (Fin (4*m))} {x y : Fin (4*m)}
    (nd : p.Nodup) (c : chain (fun x y => gapAllowed gap (fun x => x=a ∨ x=b) x y ∧ avoidPairs marks x y) p)
    (used : countLane gap a p=1) (usedB : countLane gap b p=1)
    (h : p.head?=some x) (t : p.getLast?=some y) :
    longPath (fun a b => modelAdj (m+4) a b ∧ avoidPairs (mappedPairs (shiftPoint gap) marks) a b)
      (p.length+16) (shiftPoint gap x) (shiftPoint gap y) := by
  have expanded := splice_route_marked hm hg (dualLanePatch ab ad bd) nd c h t
  rw [dual_insert_count hg ab ad bd (chain_mono (fun e => e.1) _ c),used,usedB] at expanded
  simpa [Nat.add_assoc] using expanded

#print axioms splice_single_sixteen
#print axioms splice_two_sixteen
end LongCyclePartite.FlowerBase