import LowerWalkErase

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

def CutEdge (R : V → V → Prop) (x y u v : V) : Prop :=
  R u v ∧ ¬(u=x ∧ v=y) ∧ ¬(u=y ∧ v=x)

def Bridge (R : V → V → Prop) (x y : V) : Prop :=
  R x y ∧ ¬WalkOn (CutEdge R x y) (fun _ => True) x y

theorem cut_symm {x y u v : V} (sym : ∀ {i j}, R i j → R j i)
    (e : CutEdge R x y u v) : CutEdge R x y v u :=
  ⟨sym e.1,fun h => e.2.2 ⟨h.2,h.1⟩,fun h => e.2.1 ⟨h.2,h.1⟩⟩

theorem chain_avoids_edge {x y : V} (p : List V)
    (h : chain R p) (nx : x∉p) : chain (CutEdge R x y) p := by
  induction p with
  | nil => trivial
  | cons a r ih =>
    cases r with
    | nil => trivial
    | cons b r =>
      have na : a≠x := fun e => nx (e ▸ List.mem_cons_self _ _)
      have nb : b≠x := fun e => nx (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      exact ⟨⟨h.1,fun e => na e.1,fun e => nb e.2⟩,
        ih h.2 (fun m => nx (List.mem_cons_of_mem _ m))⟩

theorem bridge_chain_unique (sym : ∀ {a b}, R a b → R b a)
    {p q : List V} {s t : V} (pn : p.Nodup) (qn : q.Nodup)
    (pc : chain (Bridge R) p) (qc : chain R q)
    (ph : p.head? = some s) (qh : q.head? = some s)
    (pe : p.getLast? = some t) (qe : q.getLast? = some t) : p=q := by
  induction p generalizing q s with
  | nil => cases ph
  | cons a r ih =>
    simp at ph
    subst s
    cases q with
    | nil => cases qh
    | cons b q =>
      simp at qh
      subst b
      cases r with
      | nil =>
        simp at pe
        subst t
        have h0 := append_end_unique (p:=[]) qn qe
        simp [h0]
      | cons y r =>
        have te : (y::r).getLast? = some t := by simpa using pe
        have notch : a ∉ y::r := (List.nodup_cons.mp pn).1
        cases q with
        | nil =>
          have e : a=t := Option.some.inj qe
          exact False.elim (notch (e.symm ▸ getLast_mem te))
        | cons z q =>
          have ze : (z::q).getLast? = some t := by simpa using qe
          have bridge := pc.1.2
          have yz : y=z := by
            apply Classical.byContradiction
            intro nyz
            have d0 : a ≠ z := fun e => (List.nodup_cons.mp qn).1 (by simp [e])
            have d1 : z ≠ y := Ne.symm nyz
            have chQ : chain (CutEdge R a y) (a::z::q) :=
              ⟨⟨qc.1,fun e => d1 e.2,fun e => d0 e.2.symm⟩,
                chain_avoids_edge _ qc.2 (List.nodup_cons.mp qn).1⟩
            have chP : chain (CutEdge R a y) (y::r) :=
              chain_avoids_edge _ (chain_mono (fun e => e.1) _ pc.2) notch
            have W1 : WalkOn (CutEdge R a y) (fun _ => True) a t :=
              ⟨a::z::q,chQ,rfl,qe,fun _ _ => trivial⟩
            have W2 : WalkOn (CutEdge R a y) (fun _ => True) y t :=
              ⟨y::r,chP,rfl,te,fun _ _ => trivial⟩
            exact bridge (walk_trans W1 (walk_symm (cut_symm sym) W2))
          subst z
          have eq := ih (List.nodup_cons.mp pn).2 (List.nodup_cons.mp qn).2
            pc.2 qc.2 rfl rfl te ze
          exact congrArg (List.cons a) eq

theorem short_bridge_ends_same {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell)
    {p : List (Vertex k n)} {x y : Vertex k n}
    (pn : p.Nodup) (pc : chain (Bridge G.adj) p)
    (ps : p.head? = some x) (pe : p.getLast? = some y)
    (min : 3 ≤ p.length) (lt : p.length < ell) :
    x.1 = y.1 := by
  apply Classical.byContradiction
  intro diff
  have ne : x≠y := fun e => diff (congrArg Prod.fst e)
  have no : ¬G.adj x y := by
    intro e
    have nd : ([x,y] : List (Vertex k n)).Nodup := by simp [ne]
    have eq := bridge_chain_unique G.symmetric pn nd pc (q:=[x,y])
      (⟨e,trivial⟩) ps rfl pe rfl
    simp [eq] at min
  obtain ⟨q,nd,ch,hs,he,len⟩ := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff no)
  have eq := bridge_chain_unique G.symmetric pn nd pc ch ps hs pe he
  rw [←eq] at len
  omega

theorem three_bridges_impossible {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (large : 5 ≤ ell)
    {a b c d : Vertex k n} (nd : ([a,b,c,d] : List (Vertex k n)).Nodup)
    (ba : Bridge G.adj a b) (bb : Bridge G.adj b c) (bc : Bridge G.adj c d) : False := by
  have n1 : ([a,b,c] : List (Vertex k n)).Nodup :=
    nd.sublist (List.sublist_append_left _ [d])
  have n2 : ([b,c,d] : List (Vertex k n)).Nodup := (List.nodup_cons.mp nd).2
  have q1 : chain (Bridge G.adj) [a,b,c] := ⟨ba,bb,trivial⟩
  have q2 : chain (Bridge G.adj) [b,c,d] := ⟨bb,bc,trivial⟩
  have q3 : chain (Bridge G.adj) [a,b,c,d] := ⟨ba,bb,bc,trivial⟩
  have h1 := short_bridge_ends_same G sat n1 q1 (x:=a) (y:=c) rfl rfl (by simp) (by simp; omega)
  have h2 := short_bridge_ends_same G sat n2 q2 (x:=b) (y:=d) rfl rfl (by simp) (by simp; omega)
  have h3 := short_bridge_ends_same G sat nd q3 (x:=a) (y:=d) rfl rfl (by simp) (by simp; omega)
  exact G.partite ba.1 (h3.trans h2.symm)

#print axioms bridge_chain_unique
#print axioms short_bridge_ends_same
#print axioms three_bridges_impossible
end LowerPath
end LongCyclePartite