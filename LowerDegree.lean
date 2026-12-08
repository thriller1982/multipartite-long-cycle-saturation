import LowerRank

namespace LongCyclePartite
namespace LowerPath
variable {V : Type}

def hit [BEq V] (x y : V) : Nat := if x==y then 1 else 0

def degreeAt [BEq V] (es : List (V × V)) (x : V) : Nat :=
  (es.map fun e => hit x e.1 + hit x e.2).sum

theorem sum_hit_absent [BEq V] [LawfulBEq V] {vs : List V} {x : V} (h : x∉vs) :
    (vs.map fun y => hit y x).sum=0 := by
  induction vs with
  | nil => rfl
  | cons a r ih =>
    have eq : a≠x := fun e => h (by simp [e])
    have tl : x∉r := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.map_cons,List.sum_cons,ih tl]
    simp [hit,eq]

theorem sum_hit_present [BEq V] [LawfulBEq V] {vs : List V} {x : V}
    (nd : vs.Nodup) (h : x∈vs) : (vs.map fun y => hit y x).sum=1 := by
  induction vs with
  | nil => cases h
  | cons a r ih =>
    obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with e|m
    · subst a
      simp only [List.map_cons,List.sum_cons,sum_hit_absent nm]
      simp [hit]
    · have eq : a≠x := fun e => nm (e ▸ m)
      simp only [List.map_cons,List.sum_cons,ih nn m]
      simp [hit,eq]

theorem sum_add_map (vs : List V) (f g : V → Nat) :
    (vs.map (fun x => f x+g x)).sum = (vs.map f).sum+(vs.map g).sum := by
  induction vs with
  | nil => rfl
  | cons a r ih => simp [ih]; omega

theorem degree_sum [BEq V] [LawfulBEq V] {vs : List V} (nd : vs.Nodup)
    (es : List (V × V)) (support : ∀ e∈es, e.1∈vs ∧ e.2∈vs) :
    (vs.map (degreeAt es)).sum = 2*es.length := by
  induction es with
  | nil =>
    have h : ∀ (ps : List V), (ps.map (degreeAt ([] : List (V×V)))).sum=0 := by
      intro ps
      induction ps with
      | nil => rfl
      | cons a r ih => simp [degreeAt] at ih ⊢; exact ih
    simpa using h vs
  | cons e r ih =>
    obtain ⟨em1,em2⟩ := support e (by simp)
    have su : ∀ f∈r, f.1∈vs ∧ f.2∈vs :=
      fun f hf => support f (List.mem_cons_of_mem _ hf)
    have step : degreeAt (e::r) = (fun x => (hit x e.1+hit x e.2)+degreeAt r x) := rfl
    rw [step,sum_add_map,sum_add_map,sum_hit_present nd em1,sum_hit_present nd em2,ih su]
    simp
    omega

theorem branch_count [BEq V] [LawfulBEq V] {vs : List V} (es : List (V×V))
    (min : ∀ v∈vs, 2≤degreeAt es v) :
    (vs.filter (fun v => decide (3≤degreeAt es v))).length + 2*vs.length ≤
      (vs.map (degreeAt es)).sum := by
  induction vs with
  | nil => simp
  | cons x q ih =>
    have lower := min x (List.mem_cons_self _ _)
    have tail := ih (fun z hz => min z (List.mem_cons_of_mem _ hz))
    by_cases h : 3≤degreeAt es x <;> simp [h] <;> omega

theorem branch_count_with_rank [BEq V] [LawfulBEq V] {vs : List V} (nd : vs.Nodup)
    (es : List (V×V)) (support : ∀ e∈es, e.1∈vs ∧ e.2∈vs)
    (min : ∀ v∈vs, 2≤degreeAt es v) {rank : Nat}
    (rk : es.length+1 = vs.length+rank) :
    (vs.filter (fun v => decide (3≤degreeAt es v))).length + 2 ≤ 2*rank := by
  have B := branch_count es min
  rw [degree_sum nd es support] at B
  omega

#print axioms degree_sum
#print axioms branch_count_with_rank
end LowerPath
end LongCyclePartite