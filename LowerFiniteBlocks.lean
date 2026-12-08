import LowerBlocks

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

noncomputable def insideList (vs : List V) (P : V → Prop) : List V := by
  classical
  exact vs.filter (fun x => decide (P x))

theorem inside_mem {vs : List V} {P : V → Prop} {x : V} :
    x ∈ insideList vs P ↔ x ∈ vs ∧ P x := by
  classical
  simp [insideList]

theorem inside_nd {vs : List V} (nd : vs.Nodup) (P : V → Prop) :
    (insideList vs P).Nodup := by
  classical
  exact nd.filter _

theorem inside_size_le {vs : List V} (P : V → Prop) : (insideList vs P).length ≤ vs.length := by
  classical
  exact List.length_filter_le _ _

theorem inside_size_lt [BEq V] [LawfulBEq V]
    {vs : List V} (nd : vs.Nodup) (all : ∀ x, x∈vs)
    {P Q : V → Prop} (subset : ∀ x, P x → Q x) {u : V} (qu : Q u) (pu : ¬P u) :
    (insideList vs P).length < (insideList vs Q).length := by
  have ndp := inside_nd nd P
  have ndq := inside_nd nd Q
  have unm : u ∉ insideList vs P := fun e => pu (inside_mem.mp e).2
  have ndup := List.nodup_cons.mpr ⟨unm,ndp⟩
  have ss : ∀ {x : V}, x ∈ (u::insideList vs P) → x∈insideList vs Q := by
    intro x h
    rcases List.mem_cons.mp h with rfl|e
    · exact inside_mem.mpr ⟨all x,qu⟩
    · exact inside_mem.mpr ⟨all x,subset x (inside_mem.mp e).2⟩
  have bound := EdgeLists.subLength ndup ndq @ss
  simp only [List.length_cons] at bound
  omega

theorem exists_maximal_robust [BEq V] [LawfulBEq V]
    {vs : List V} (nd : vs.Nodup) (all : ∀ x, x∈vs)
    {ok : V → Prop} (rob : Robust R ok) :
    ∃ B, MaximalRobust R B ∧ ∀ x, ok x → B x := by
  have step : ∀ measure : Nat, ∀ P : V → Prop, Robust R P →
      vs.length-(insideList vs P).length=measure →
      ∃ Q, MaximalRobust R Q ∧ ∀ x, P x → Q x := by
    intro measure
    induction measure using Nat.strongRecOn with
    | ind m ih =>
      intro P pr eq
      classical
      by_cases good : MaximalRobust R P
      · exact ⟨P,good,fun _ e => e⟩
      · have grow : ∃ K : V → Prop, Robust R K ∧ (∀ x, P x → K x) ∧ ∃ x, K x ∧ ¬P x := by
          apply Classical.byContradiction
          intro no
          apply good
          refine ⟨pr,?_⟩
          intro K kr sub x xk
          apply Classical.byContradiction
          intro xp
          exact no ⟨K,kr,sub,x,xk,xp⟩
        obtain ⟨K,kr,sk,u,uk,up⟩ := grow
        have lt := inside_size_lt nd all sk uk up
        have ub := inside_size_le (vs:=vs) K
        obtain ⟨Q,qm,qs⟩ := ih (vs.length-(insideList vs K).length)
          (by omega) K kr rfl
        exact ⟨Q,qm,fun x px => qs x (sk x px)⟩
  exact step _ _ rob rfl

theorem robust_edge (sym : ∀ {a b}, R a b → R b a) {u v : V} (e : R u v) :
    Robust R (fun x => x=u ∨ x=v) := by
  intro d x y xm ym xd yd
  rcases xm with h|h <;> rcases ym with g|g <;> subst x <;> subst y
  · exact walk_refl ⟨Or.inl rfl,xd⟩
  · refine ⟨[u,v],⟨e,trivial⟩,rfl,rfl,?_⟩
    intro z zm
    rcases List.mem_cons.mp zm with rfl|zm
    · exact ⟨Or.inl rfl,xd⟩
    · obtain rfl := List.mem_singleton.mp zm
      exact ⟨Or.inr rfl,yd⟩
  · exact walk_symm sym (by
      refine ⟨[u,v],⟨e,trivial⟩,rfl,rfl,?_⟩
      intro z zm
      rcases List.mem_cons.mp zm with rfl|zm
      · exact ⟨Or.inl rfl,yd⟩
      · obtain rfl := List.mem_singleton.mp zm
        exact ⟨Or.inr rfl,xd⟩)
  · exact walk_refl ⟨Or.inr rfl,xd⟩

theorem maximal_block_for_edge [BEq V] [LawfulBEq V]
    {vs : List V} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (sym : ∀ {x y}, R x y → R y x) {u v : V} (e : R u v) :
    ∃ P, MaximalRobust R P ∧ P u ∧ P v := by
  obtain ⟨P,h,s⟩ := exists_maximal_robust vn all (robust_edge (R:=R) (u:=u) (v:=v) (fun h => sym h) e)
  exact ⟨P,h,s u (Or.inl rfl),s v (Or.inr rfl)⟩

#print axioms exists_maximal_robust
#print axioms maximal_block_for_edge
end LowerPath
end LongCyclePartite