import LowerEars

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem robust_union_two {A B : V → Prop}
    (robA : Robust R A) (robB : Robust R B)
    {u v : V} (ua : A u) (ub : B u) (va : A v) (vb : B v) (uv : u≠v) :
    Robust R (fun x => A x ∨ B x) := by
  intro d x y hx hy xd yd
  have both : ∃ w, A w ∧ B w ∧ w≠d := by
    by_cases h : u=d
    · exact ⟨v,va,vb,fun e => uv (h.trans e.symm)⟩
    · exact ⟨u,ua,ub,h⟩
  obtain ⟨w,wa,wb,wd⟩ := both
  let ok := fun z => (A z ∨ B z) ∧ z≠d
  have left : ∀ {i j}, A i → A j → i≠d → j≠d → WalkOn R ok i j :=
    fun ai aj di dj => walk_mono (robA d _ _ ai aj di dj) (fun _ z => ⟨Or.inl z.1,z.2⟩)
  have right : ∀ {i j}, B i → B j → i≠d → j≠d → WalkOn R ok i j :=
    fun bi bj di dj => walk_mono (robB d _ _ bi bj di dj) (fun _ z => ⟨Or.inr z.1,z.2⟩)
  rcases hx with xA|xB <;> rcases hy with yA|yB
  · exact left xA yA xd yd
  · exact walk_trans (left xA wa xd wd) (right wb yB wd yd)
  · exact walk_trans (right xB wb xd wd) (left wa yA wd yd)
  · exact right xB yB xd yd

theorem maximal_robust_overlap {A B : V → Prop}
    (am : MaximalRobust R A) (bm : MaximalRobust R B)
    {u v : V} (ua : A u) (ub : B u) (va : A v) (vb : B v) (uv : u≠v) :
    ∀ x, A x ↔ B x := by
  have r := robust_union_two am.1 bm.1 ua ub va vb uv
  intro x
  exact ⟨fun xa => bm.2 _ r (fun _ w => Or.inr w) x (Or.inl xa),
    fun xb => am.2 _ r (fun _ w => Or.inl w) x (Or.inr xb)⟩

theorem walk_from_first_to_member {ok : V → Prop} {p : List V} {s x : V}
    (ch : chain R p) (hs : p.head? = some s)
    (all : ∀ u ∈ p, ok u) (hm : x∈p) : WalkOn R ok s x := by
  obtain ⟨l,r,he⟩ := List.append_of_mem hm
  let pref := l++[x]
  have eq : p = pref++r := by simp [he,pref,List.append_assoc]
  refine ⟨pref,chain_left _ _ (eq ▸ ch),?_,?_,?_⟩
  · cases l with
    | nil => simpa [he,pref] using hs
    | cons a r => simpa [he,pref] using hs
  · change (l++[x]).getLast? = some x
    rw [List.getLast?_append]; rfl
  · intro y hy
    exact all y (eq.symm ▸ List.mem_append_left _ hy)

theorem walk_between_members {ok : V → Prop} (sym : ∀ {u v}, R u v → R v u)
    {p : List V} {x y : V} (ch : chain R p) (all : ∀ u ∈ p, ok u)
    (xm : x∈p) (ym : y∈p) : WalkOn R ok x y := by
  cases p with
  | nil => cases xm
  | cons a p =>
    exact walk_trans (walk_symm sym (walk_from_first_to_member ch rfl all xm))
      (walk_from_first_to_member ch rfl all ym)

theorem rotated_deleted_chain {p l r : List V} {d a b : V}
    (eq : p=l++d::r) (ch : chain R p) (hs : p.head? = some a)
    (he : p.getLast? = some b) (closing : R b a) :
    chain R (r++l) := by
  subst p
  have cl : chain R l := chain_left _ _ ch
  have cr : chain R r := chain_right (l++[d]) _ (by simpa [List.append_assoc] using ch)
  cases l with
  | nil => simpa using cr
  | cons x l =>
    cases r with
    | nil => exact cl
    | cons y r =>
      have firstL : (x::l).head? = some a := hs
      have lastR : (y::r).getLast? = some b := by simpa [List.getLast?_append,List.getLast?_cons] using he
      exact chain_join cr cl lastR firstL closing

theorem cycle_vertices_robust {p : List V} {a b : V}
    (sym : ∀ {u v}, R u v → R v u)
    (nd : p.Nodup) (ch : chain R p) (hs : p.head? = some a)
    (he : p.getLast? = some b) (closing : R b a) :
    Robust R (fun u => u∈p) := by
  intro d x y xm ym xd yd
  by_cases dm : d∈p
  · obtain ⟨l,r,eq⟩ := List.append_of_mem dm
    have facts := List.pairwise_append.mp (eq ▸ nd)
    have dnL : d ∉ l := fun e => facts.2.2 d e d (by simp) rfl
    have dnR : d ∉ r := (List.nodup_cons.mp facts.2.1).1
    have all : ∀ u ∈ r++l, u∈p ∧ u≠d := by
      intro u hm
      rcases List.mem_append.mp hm with rm|lm
      · exact ⟨eq.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ rm),
          fun e => dnR (e ▸ rm)⟩
      · exact ⟨eq.symm ▸ List.mem_append_left _ lm,fun e => dnL (e ▸ lm)⟩
    have sub : ∀ {i}, i∈p → i≠d → i∈r++l := by
      intro i hm ne
      rw [eq] at hm
      rcases List.mem_append.mp hm with lm|rm
      · exact List.mem_append_right _ lm
      · exact List.mem_append_left _ ((List.mem_cons.mp rm).resolve_left ne)
    exact walk_between_members sym (rotated_deleted_chain eq ch hs he closing)
      all (sub xm xd) (sub ym yd)
  · exact walk_between_members sym ch (fun i im => ⟨im,fun e => dm (e ▸ im)⟩) xm ym

#print axioms maximal_robust_overlap
#print axioms cycle_vertices_robust
end LowerPath
end LongCyclePartite