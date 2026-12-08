import TwinTransferCore

namespace LongCyclePartite.TwinTransfer
open LowerPath (EdgeEq)

variable {r s : Nat} (D : Base r s)

structure Inflated (D : Base r s) (ok : Fin s → Prop) (useTwin : Bool)
    (p : List (Fin r)) (x y : Fin r) where
  route : List (Point r s)
  nodup : route.Nodup
  follows : chain (adj D) route
  first : route.head?=some (.old x)
  last : route.getLast?=some (.old y)
  size : route.length=2*p.length-1
  oldInside : ∀ z, Point.old z∈route → z∈p
  middleInside : ∀ j, midLabel D useTwin j∈route →
    ok j ∧ (D.endpoints j).1∈p ∧ (D.endpoints j).2∈p
  types : ∀ t∈route, (∃ z, t=.old z) ∨ ∃ j,t=midLabel D useTwin j

theorem inflate {ok : Fin s → Prop} (useTwin : Bool)
    (p : List (Fin r)) (pn : p.Nodup) (c : chain (oldWhen D ok) p)
    {x y : Fin r} (hx : p.head?=some x) (hy : p.getLast?=some y) :
    Nonempty (Inflated D ok useTwin p x y) := by
  induction p generalizing x y with
  | nil => cases hx
  | cons a t ih =>
    have ax : a=x := Option.some.inj hx
    subst a
    cases t with
    | nil =>
      have xy : x=y := Option.some.inj hy
      subst y
      refine ⟨⟨[.old x],by simp,trivial,rfl,rfl,rfl,?_,?_,?_⟩⟩
      · intro z zm
        have eq := List.mem_singleton.mp zm
        exact List.mem_singleton.mpr (Point.old.inj eq)
      · intro j h
        exact False.elim (label_old_ne D useTwin j x (List.mem_singleton.mp h))
      · intro z h
        exact Or.inl ⟨x,List.mem_singleton.mp h⟩
    | cons b t =>
      obtain ⟨nm,nd⟩ := List.nodup_cons.mp pn
      have last : (b::t).getLast?=some y := by simpa using hy
      obtain ⟨Q⟩ := ih nd c.2 rfl last
      obtain ⟨e,good,key⟩ := c.1
      have onboard := edgeEq_endpoints D key
      have ex : adj D (.old x) (midLabel D useTwin e) := labeled_edge D onboard.1
      have eb : adj D (midLabel D useTwin e) (.old b) := adj_sym D (labeled_edge D onboard.2)
      have xnot : Point.old x∉Q.route := fun m => nm (Q.oldInside x m)
      have enot : midLabel D useTwin e∉Q.route := by
        intro m
        obtain ⟨_,u,v⟩ := Q.middleInside e m
        exact nm (onboard.1.elim (fun h => h.symm ▸ u) (fun h => h.symm ▸ v))
      let route := Point.old x::midLabel D useTwin e::Q.route
      have qnd : route.Nodup := by
        apply List.nodup_cons.mpr
        exact ⟨fun m => (List.mem_cons.mp m).elim (fun h => label_old_ne D useTwin e x h.symm) xnot,
          List.nodup_cons.mpr ⟨enot,Q.nodup⟩⟩
      have qch : chain (adj D) route := ⟨ex,chain_prepend Q.follows Q.first eb⟩
      have ql : route.getLast?=some (.old y) := by
        change (Point.old x::midLabel D useTwin e::Q.route).getLast?=some (.old y)
        rw [List.getLast?_cons,List.getLast?_cons,Q.last]
        rfl
      have qsz : route.length=2*(x::b::t).length-1 := by
        have sz := Q.size
        simp only [route,List.length_cons] at sz ⊢
        omega
      refine ⟨⟨route,qnd,qch,rfl,ql,qsz,?_,?_,?_⟩⟩
      · intro z zm
        rcases List.mem_cons.mp zm with a|m
        · exact List.mem_cons.mpr (Or.inl (Point.old.inj a))
        rcases List.mem_cons.mp m with a|m
        · exact False.elim (label_old_ne D useTwin e z a.symm)
        · exact List.mem_cons_of_mem _ (Q.oldInside z m)
      · intro j jm
        rcases List.mem_cons.mp jm with a|m
        · exact False.elim (label_old_ne D useTwin j x a)
        rcases List.mem_cons.mp m with a|m
        · have eq := label_inj D useTwin a
          subst j
          refine ⟨good,?_⟩
          rcases key with ⟨xE,bE⟩|⟨xE,bE⟩
          · exact ⟨xE ▸ List.mem_cons_self _ _,bE ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _)⟩
          · exact ⟨bE ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _),xE ▸ List.mem_cons_self _ _⟩
        · have z := Q.middleInside j m
          exact ⟨z.1,List.mem_cons_of_mem _ z.2.1,List.mem_cons_of_mem _ z.2.2⟩
      · intro q qm
        rcases List.mem_cons.mp qm with m|m
        · exact Or.inl ⟨x,m⟩
        rcases List.mem_cons.mp m with m|m
        · exact Or.inr ⟨e,m⟩
        · exact Q.types q m

theorem inflated_avoid_mid {ok : Fin s → Prop} {useTwin : Bool} {p : List (Fin r)} {x y : Fin r}
    (Q : Inflated D ok useTwin p x y) {j : Fin s} (no : ¬ok j) :
    Point.mid j∉Q.route := by
  intro m
  rcases Q.types _ m with ⟨_,f⟩|⟨i,f⟩
  · cases f
  · have eq := label_mid_low D f.symm
    subst i
    exact no (Q.middleInside j (f ▸ m)).1

theorem inflated_no_point_if_no_label {ok : Fin s → Prop} {useTwin : Bool} {p : List (Fin r)} {x y : Fin r}
    (Q : Inflated D ok useTwin p x y) {z : Point r s}
    (notOld : ∀ u, z≠.old u) (no : ∀ j, ok j → z≠midLabel D useTwin j) : z∉Q.route := by
  intro m
  rcases Q.types _ m with ⟨u,e⟩|⟨j,e⟩
  · exact notOld _ e
  · exact no _ (Q.middleInside j (e ▸ m)).1 e

theorem inflated_no_relay {ok : Fin s → Prop} {useTwin : Bool} {p : List (Fin r)} {x y : Fin r}
    (Q : Inflated D ok useTwin p x y) : Point.relayOne∉Q.route ∧ Point.relayTwo∉Q.route := by
  constructor
  · apply inflated_no_point_if_no_label D Q
    · intro u e; cases e
    · intro j _ e
      unfold midLabel at e
      split at e <;> cases e
  · apply inflated_no_point_if_no_label D Q
    · intro u e; cases e
    · intro j _ e
      unfold midLabel at e
      split at e <;> cases e

#print axioms inflate
end LongCyclePartite.TwinTransfer