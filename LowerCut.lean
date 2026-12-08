import LowerLocal

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem split_first_bad (P : V → Prop) {p : List V} (has : ∃ a ∈ p, ¬P a) :
    ∃ (l r : List V) (x : V), p = l++x::r ∧ ¬P x ∧ (∀ u ∈ l, P u) := by
  induction p with
  | nil => simp at has
  | cons a q ih =>
    by_cases pa : P a
    · have hq : ∃ b ∈ q, ¬P b := by
        obtain ⟨x,hm,ne⟩ := has
        rcases List.mem_cons.mp hm with rfl|m
        · exact False.elim (ne pa)
        · exact ⟨x,m,ne⟩
      obtain ⟨l,r,x,hx,nx,ins⟩ := ih hq
      refine ⟨a::l,r,x,congrArg (List.cons a) hx,nx,?_⟩
      intro u hm
      rcases List.mem_cons.mp hm with rfl|m
      · exact pa
      · exact ins u m
    · exact ⟨[],q,a,rfl,pa,by simp⟩

theorem join_boundary {p q : List V} {x y : V}
    (c : chain R (p++q)) (pLast : p.getLast? = some x) (qHead : q.head? = some y) :
    R x y := by
  induction p with
  | nil => cases pLast
  | cons a t ih =>
    cases t with
    | nil =>
      cases q with
      | nil => cases qHead
      | cons b r =>
        simp at pLast qHead
        subst a
        subst b
        exact c.1
    | cons b r => exact ih c.2 (by simpa using pLast)

theorem some_last_of_nonempty {p : List V} (h : p ≠ []) : ∃ x, p.getLast? = some x := by
  cases t : p.getLast? with
  | some x => exact ⟨x,rfl⟩
  | none => exact False.elim (h (List.getLast?_eq_none_iff.mp t))

theorem all_inside_ending {inside : V → Prop} {a b : V}
    (sym : ∀ {u v}, R u v → R v u)
    (boundary : ∀ {u v}, R u v → inside u → ¬inside v → u=a ∨ u=b)
    {p : List V} {t : V} (chainP : chain R p) (last : p.getLast? = some t)
    (tIn : inside t) (na : a ∉ p) (nb : b ∉ p) : ∀ y ∈ p, inside y := by
  induction p with
  | nil => simp
  | cons x q ih =>
    cases q with
    | nil =>
      simp at last
      subst x
      simp [tIn]
    | cons y q =>
      have all := ih chainP.2 (by simpa using last)
        (fun m => na (List.mem_cons_of_mem _ m)) (fun m => nb (List.mem_cons_of_mem _ m))
      intro z hm
      rcases List.mem_cons.mp hm with rfl|m
      · apply Classical.byContradiction
        intro nx
        have ey : y=a ∨ y=b := boundary (sym chainP.1) (all y (List.mem_cons_self _ _)) nx
        rcases ey with rfl | rfl
        · exact na (by simp)
        · exact nb (by simp)
      · exact all z m

theorem detour_split {inside : V → Prop} {a b t : V} {p : List V}
    (sym : ∀ {u v}, R u v → R v u)
    (boundary : ∀ {u v}, R u v → inside u → ¬inside v → u=a ∨ u=b)
    (aIn : inside a) (tIn : inside t) (nd : p.Nodup) (cP : chain R p)
    (hs : p.head? = some a) (he : p.getLast? = some t)
    (has : ∃ x ∈ p, ¬inside x) :
    ∃ (q r : List V), p = (a::q)++b::r ∧
      (∀ u ∈ q, ¬inside u) ∧ (∀ u ∈ r, inside u) := by
  obtain ⟨l,s,x,eq,nx,allL⟩ := split_first_bad inside has
  have lne : l ≠ [] := by
    intro el
    have cl : x=a := Option.some.inj (by simpa [eq,el] using hs)
    exact nx (cl ▸ aIn)
  obtain ⟨i,li⟩ := some_last_of_nonempty lne
  have c1 : R i x := join_boundary (p:=l) (q:=x::s) (eq ▸ cP) li rfl
  have iport := boundary c1 (allL i (getLast_mem li)) nx
  have hr : ∃ y ∈ x::s, ¬¬inside y := by
    have ls : (x::s).getLast? = some t := by
      cases s with
      | nil => simpa [eq] using he
      | cons z s =>
        have ze : (z::s).getLast? = some t := by simpa [eq,List.getLast?_cons] using he
        exact (by simpa using ze)
    exact ⟨t,getLast_mem ls,fun e => e tIn⟩
  obtain ⟨q,r,y,eq2,yy,allQ⟩ := split_first_bad (fun u => ¬inside u) hr
  have qne : q ≠ [] := by
    intro q0
    have xx : x=y := Option.some.inj (by simpa [q0] using congrArg List.head? eq2)
    exact yy (xx ▸ nx)
  obtain ⟨j,jq⟩ := some_last_of_nonempty qne
  have eq3 : p = l++q++y::r := by rw [eq,eq2,List.append_assoc]
  have cp3 : chain R (l++q++y::r) := eq3 ▸ cP
  have cy : chain R (q++y::r) := chain_right l _ (by simpa [List.append_assoc] using cp3)
  have yop : y=a ∨ y=b := boundary (sym (join_boundary cy jq rfl))
    (Classical.byContradiction yy) (allQ j (getLast_mem jq))
  obtain ⟨l₀,el⟩ := List.getLast?_eq_some_iff.mp li
  have form : p = ((l₀++[i])++q)++y::r := by simpa [el] using eq3
  have pp : ((l₀++[i])++q) ≠ [] := by simp
  have yna : y ≠ a := by
    intro ea
    subst y
    exact pp (prepend_start_unique (form ▸ nd) (form ▸ hs))
  have yb : y=b := yop.resolve_left yna
  have ia : i=a := by
    rcases iport with ia|ib
    · exact ia
    · have nd' : ((l₀++[i])++q++y::r).Nodup := form ▸ nd
      have disj := (List.pairwise_append.mp nd').2.2
      exact False.elim (disj i (by simp) y (by simp) (ib.trans yb.symm))
  subst i
  subst y
  have form' : p = l₀++a::(q++b::r) := by simpa [List.append_assoc] using form
  have l0 := prepend_start_unique (form' ▸ nd) (form' ▸ hs)
  have f : p = (a::q)++b::r := by simpa [l0] using form'
  have nae : a ∉ r := (List.nodup_cons.mp (f ▸ nd)).1 ∘
    (fun h => List.mem_append_right q (List.mem_cons_of_mem _ h))
  have nbe : b ∉ r := (List.nodup_cons.mp ((List.pairwise_append.mp (f ▸ nd)).2.1)).1
  refine ⟨q,r,f,allQ,?_⟩
  cases r with
  | nil => simp
  | cons w r =>
    have er : (w::r).getLast? = some t := by simpa [f,List.getLast?_cons] using he
    have cr : chain R (w::r) := by
      exact chain_right ((a::q)++[b]) _ (by simpa [f,List.append_assoc] using cP)
    exact all_inside_ending sym boundary cr er tIn nae nbe

#print axioms detour_split
end LowerPath
end LongCyclePartite