import LowerCharge

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

def WalkOn (R : V → V → Prop) (ok : V → Prop) (a b : V) : Prop :=
  ∃ l : List V, chain R l ∧ l.head? = some a ∧ l.getLast? = some b ∧ ∀ x ∈ l, ok x

theorem walk_refl {ok : V → Prop} {a : V} (h : ok a) : WalkOn R ok a a := by
  refine ⟨[a],trivial,rfl,rfl,?_⟩
  intro z hm
  obtain rfl := List.mem_singleton.mp hm
  exact h

theorem walk_mono {ok ok' : V → Prop} {a b : V}
    (h : WalkOn R ok a b) (sub : ∀ v, ok v → ok' v) : WalkOn R ok' a b := by
  obtain ⟨l,c,f,e,all⟩ := h
  exact ⟨l,c,f,e,fun x hm => sub x (all x hm)⟩

theorem walk_symm {ok : V → Prop} {a b : V} (sym : ∀ {x y}, R x y → R y x)
    (h : WalkOn R ok a b) : WalkOn R ok b a := by
  obtain ⟨l,c,f,e,all⟩ := h
  refine ⟨l.reverse,chain_reverse sym l c,?_,?_,?_⟩
  · simpa [List.head?_reverse] using e
  · simpa [List.getLast?_reverse] using f
  · exact fun x hm => all x (List.mem_reverse.mp hm)

theorem walk_trans {ok : V → Prop} {a b c : V}
    (h : WalkOn R ok a b) (g : WalkOn R ok b c) : WalkOn R ok a c := by
  obtain ⟨l,cl,hl,el,al⟩ := h
  obtain ⟨q,cq,hq,eq,aq⟩ := g
  cases q with
  | nil => cases hq
  | cons x q =>
    simp at hq
    subst x
    cases q with
    | nil =>
      simp at eq
      subst c
      exact ⟨l,cl,hl,el,al⟩
    | cons y q =>
      refine ⟨l++y::q,chain_join cl cq.2 el rfl cq.1,?_,?_,?_⟩
      · cases l with
        | nil => cases hl
        | cons z r => exact hl
      · rw [List.getLast?_append]
        rw [show (y::q).getLast? = some c from by simpa using eq]
        rfl
      · intro z hz
        rcases List.mem_append.mp hz with m|m
        · exact al z m
        · exact aq z (List.mem_cons_of_mem _ m)

theorem walk_ends {ok : V → Prop} {a b : V} (h : WalkOn R ok a b) : ok a ∧ ok b := by
  obtain ⟨l,_,s,t,all⟩ := h
  exact ⟨all a (mem_first s), all b (getLast_mem t)⟩

theorem walk_of_path {a b : V} {ell : Nat} (h : longPath R ell a b) :
    WalkOn R (fun _ => True) a b := by
  obtain ⟨l,_,c,s,t,_⟩ := h
  exact ⟨l,c,s,t,fun _ _ => trivial⟩

theorem host_connectivity {k n ell : Nat}
    (hk : 2 ≤ k) (hn : 0 < n) {G : HostSubgraph k n}
    (sat : saturated G ell) (x y : Vertex k n) : WalkOn G.adj (fun _ => True) x y := by
  classical
  have one : ∀ u v : Vertex k n, u.1 ≠ v.1 → WalkOn G.adj (fun _ => True) u v := by
    intro u v ne
    by_cases h : G.adj u v
    · exact ⟨[u,v],⟨h,trivial⟩,rfl,rfl,fun _ _ => trivial⟩
    · exact walk_of_path (paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ ne h))
  by_cases ne : x.1 ≠ y.1
  · exact one x y ne
  · have eq : x.1=y.1 := Classical.byContradiction ne
    let j : Fin k := if x.1.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have jn : x.1≠j := by
      intro e
      have ex := congrArg Fin.val e
      by_cases h : x.1.val=0 <;> simp [j,h] at ex
    let z : Vertex k n := (j,⟨0,hn⟩)
    exact walk_trans (one x z jn) (one z y (fun e => jn (eq.trans e.symm)))

theorem reaches_an_end_avoiding {p : List V} {a b x d : V}
    (sym : ∀ {u v}, R u v → R v u)
    (nd : p.Nodup) (ch : chain R p) (hs : p.head? = some a) (he : p.getLast? = some b)
    (xm : x ∈ p) (xd : x ≠ d) :
    WalkOn R (fun v => v ∈ p ∧ v ≠ d) x a ∨
      WalkOn R (fun v => v ∈ p ∧ v ≠ d) x b := by
  obtain ⟨l,q,rfl⟩ := List.append_of_mem xm
  by_cases dm : d ∈ l
  · apply Or.inr
    have facts := List.pairwise_append.mp nd
    have dr : d ∉ x::q := fun h => facts.2.2 d dm d h rfl
    refine ⟨x::q,chain_right l _ ch,rfl,?_,?_⟩
    · rw [List.getLast?_append] at he
      cases h : (x::q).getLast? with
      | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp h))
      | some z => simpa [h] using he
    · exact fun y hm => ⟨List.mem_append_right _ hm,fun e => dr (e ▸ hm)⟩
  · apply Or.inl
    apply walk_symm sym
    have eqL : l++x::q = (l++[x])++q := by simp [List.append_assoc]
    have lc : chain R (l++[x]) := chain_left _ _ (eqL ▸ ch)
    refine ⟨l++[x],lc,?_,?_,?_⟩
    · cases l with
      | nil => exact hs
      | cons a r => exact hs
    · rw [List.getLast?_append]; rfl
    · intro v hm
      refine ⟨?_,?_⟩
      · rw [eqL]
        exact List.mem_append_left _ hm
      · intro e
        subst v
        rcases List.mem_append.mp hm with hm|hm
        · exact dm hm
        · exact xd (List.mem_singleton.mp hm).symm

#print axioms host_connectivity
#print axioms reaches_an_end_avoiding
end LowerPath
end LongCyclePartite