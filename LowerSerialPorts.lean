import LowerContract

namespace LongCyclePartite
namespace LowerPath

private theorem close_detour_with_inner {V : Type} {R : V → V → Prop} {a b : V}
    {p r : List V} (sym : ∀ {i j}, R i j → R j i)
    (pn : p.Nodup) (pc : chain R p) (pf : p.head? = some a) (pe : p.getLast? = some b)
    (rn : r.Nodup) (rc : chain R (a::(r++[b])))
    (disj : ∀ x∈p, x∉r)
    {ell : Nat} (el : ell≤p.length) (el3 : 3≤p.length) : longCycle R ell := by
  have cr := chain_reverse sym _ rc
  have cr' : chain R (b::(r.reverse++[a])) := by simpa [List.reverse_cons] using cr
  cases eq : r.reverse with
  | nil =>
    rw [eq] at cr'
    exact ⟨p,a,b,pn,pc,pf,pe,cr'.1,el,el3⟩
  | cons c t =>
    rw [eq] at cr'
    let back := c::t
    have ndback : back.Nodup := by
      change (c::t).Nodup
      rw [←eq]
      exact List.pairwise_reverse.mpr (rn.imp Ne.symm)
    have nd : (p++back).Nodup := by
      apply EdgeLists.append_nd pn ndback
      intro x xm y ym h
      subst y
      apply disj x xm
      apply List.mem_reverse.mp
      simpa [eq,back] using ym
    obtain ⟨z,zl⟩ := some_last_of_nonempty (p:=back) (by simp [back])
    have pre : chain R (back++[a]) := cr'.2
    have cab : R z a := join_boundary pre zl rfl
    have pch := chain_join pc (chain_left _ _ pre) pe (show back.head?=some c from rfl) cr'.1
    have most : (p++back).getLast? = some z := by rw [List.getLast?_append,zl]; rfl
    have start : (p++back).head? = some a := by
      cases p with
      | nil => cases pf
      | cons h t => exact pf
    exact ⟨p++back,a,z,nd,pch,start,most,cab,by simp; omega,by simp; omega⟩

theorem two_port_end_to_end_short {V : Type} [BEq V] [LawfulBEq V]
    {R : V → V → Prop} {a b : V} {I r : List V}
    (sym : ∀ {u v}, R u v → R v u)
    (inA : a∈I) (inB : b∈I)
    (boundary : ∀ {i j}, R i j → i∈I → j∉I → i=a ∨ i=b)
    (rn : r.Nodup) (notA : a∉r) (notB : b∉r) (rc : chain R (a::(r++[b])))
    (inner : ∀ x∈r, x∈I) {ell : Nat} (el : 3≤ell) (small : I.length<ell)
    (noLong : ¬longCycle R ell) (pth : longPath R ell a b) : False := by
  obtain ⟨p,pn,pc,pf,pe,pl⟩ := pth
  by_cases outside : ∃ x∈p, x∉I
  · obtain ⟨q,t,eq,ex,_⟩ := detour_split sym boundary inA inB pn pc pf pe outside
    have eq1 : p=(a::q)++b::t := eq
    have empty := append_end_unique (p:=a::q) (eq1 ▸ pn) (eq1 ▸ pe)
    subst t
    have disj : ∀ x∈p, x∉r := by
      intro x xm rm
      rw [eq] at xm
      rcases List.mem_append.mp xm with l|m
      · rcases List.mem_cons.mp l with rfl|e
        · exact notA rm
        · exact ex x e (inner x rm)
      · have eb : x=b := List.mem_singleton.mp m
        subst x
        exact notB rm
    exact noLong (close_detour_with_inner sym pn pc pf pe rn rc disj pl (by omega))
  · have sub : ∀ {x}, x∈p → x∈I := fun {x} hm =>
      Classical.byContradiction (fun h => outside ⟨x,hm,h⟩)
    have enough := sub_length_left_nodup pn @sub
    omega

theorem two_port_missing_same_part {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {a b : Vertex k n} (aa : A a) (ab : A b) {I r : List (Vertex k n)}
    (inA : a∈I) (inB : b∈I)
    (boundary : ∀ {i j}, Induced G.adj A i j → i∈I → j∉I → i=a ∨ i=b)
    (rn : r.Nodup) (notA : a∉r) (notB : b∉r)
    (rc : chain (Induced G.adj A) (a::(r++[b])))
    (inner : ∀ x∈r, x∈I) (el : 3≤ell) (small : I.length<ell)
    (no : ¬G.adj a b) : a.1=b.1 := by
  apply Classical.byContradiction
  intro diff
  let B := Induced G.adj A
  have sym : ∀ {u v}, B u v → B v u := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have noLong : ¬longCycle B ell := by
    rintro ⟨l,x,y,nd,cc,f,e,cl,ln,l3⟩
    exact sat.1 ⟨l,x,y,nd,chain_mono (fun h => h.1) _ cc,f,e,cl.1,ln,l3⟩
  have p := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff no)
  exact two_port_end_to_end_short sym inA inB (fun e => boundary e) rn notA notB rc inner el small noLong
    (maximal_robust_captures G.symmetric bm aa ab p)

#print axioms two_port_end_to_end_short
#print axioms two_port_missing_same_part
end LowerPath
end LongCyclePartite