import LowerUnionCost

namespace LongCyclePartite
namespace LowerPath
variable {k n ell : Nat}

theorem saturated_has_cyclic_block
    (G : HostSubgraph k n) (sat : saturated G ell) (large : 5≤ell)
    (hk : 3≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (nd : vs.Nodup) (all : ∀ x, x∈vs) :
    ∃ a : Vertex k n, InCyclicBlock G.adj a := by
  apply Classical.byContradiction
  intro no
  have every : ∀ {i j}, G.adj i j → Bridge G.adj i j := fun e =>
    noCyclic_bridge (R:=G.adj) nd all (fun h => G.symmetric h)
      (fun h eq => G.partite h (congrArg Prod.fst eq)) e (fun h => no ⟨_,h⟩)
  have complete : ∀ a b : Vertex k n, a.1≠b.1 → G.adj a b := by
    intro a b d
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,pn,cp,_,_,len⟩ := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ d ne)
    have ch := chain_mono (fun e => every e) p cp
    cases p with
    | nil => simp at len; omega
    | cons x r =>
      cases r with
      | nil => simp at len; omega
      | cons y r =>
        cases r with
        | nil => simp at len; omega
        | cons z r =>
          cases r with
          | nil => simp at len; omega
          | cons w r =>
            have qn := pn.sublist (List.sublist_append_left [x,y,z,w] r)
            exact three_bridges_impossible G sat large qn ch.1 ch.2.1 ch.2.2.1
  let a : Vertex k n := (⟨0,by omega⟩,⟨0,hn⟩)
  let b : Vertex k n := (⟨1,by omega⟩,⟨0,hn⟩)
  let c : Vertex k n := (⟨2,by omega⟩,⟨0,hn⟩)
  have ab : a.1≠b.1 := by intro e; have h := congrArg Fin.val e; change 0=1 at h; omega
  have bc : b.1≠c.1 := by intro e; have h := congrArg Fin.val e; change 1=2 at h; omega
  have ac : a.1≠c.1 := by intro e; have h := congrArg Fin.val e; change 0=2 at h; omega
  have e := every (complete a c ac)
  have neAB : a≠b := fun h => ab (congrArg Prod.fst h)
  have neBC : b≠c := fun h => bc (congrArg Prod.fst h)
  have neAC : a≠c := fun h => ac (congrArg Prod.fst h)
  exact e.2 ⟨[a,b,c],
    ⟨⟨complete a b ab,fun h => neBC h.2,fun h => neAC h.1⟩,
      ⟨complete b c bc,fun h => neAB h.1.symm,fun h => neBC h.1⟩,trivial⟩,
    rfl,rfl,fun _ _ => trivial⟩

theorem distinct_blocks_overlap_at_most_one
    {V : Type} {R : V→V→Prop} (A B : V→Prop)
    (am : MaximalRobust R A) (bm : MaximalRobust R B) (neq : ¬ ∀ x, A x ↔ B x) :
    ∀ {x y}, A x → B x → A y → B y → x=y := by
  intro x y ax bx ay by'
  apply Classical.byContradiction
  intro h
  exact neq (maximal_robust_overlap am bm ax bx ay by' h)

theorem one_bridge_cross_nonedge {V : Type} {R : V→V→Prop}
    {A B : V→Prop} (am : MaximalRobust R A) (bm : MaximalRobust R B)
    {a b x y : V} (aa : A a) (bb : B b) (ax : A x) (by' : B y)
    (ab : ¬A b) (ba : ¬B a) (xa : x≠a) (ya : y≠a) (edge : Bridge R a b) :
    ¬ R x y := by
  intro e
  have P := walk_avoid_cut_right (x:=a) (y:=b) (walk_mono
    (am.1 b a x aa ax (fun e => ab (e ▸ aa)) (fun e => ab (e ▸ ax))) (fun _ z => z.2))
  have Q := walk_avoid_cut_left (x:=a) (y:=b) (walk_mono
    (bm.1 a y b by' bb ya (fun e => ba (e ▸ bb))) (fun _ z => z.2))
  exact edge.2 (walk_trans (walk_trans P
    ⟨[x,y],⟨⟨e,fun z => xa z.1,fun z => ya z.2⟩,trivial⟩,rfl,rfl,fun _ _ => trivial⟩) Q)

theorem two_bridge_cross_nonedge {V : Type} {R : V→V→Prop}
    (sym : ∀ {a b}, R a b → R b a)
    {A B : V→Prop} (am : MaximalRobust R A) (bm : MaximalRobust R B)
    {a b c x y : V} (aa : A a) (bb : B b) (ax : A x) (by' : B y)
    (ba : ¬B a) (ca : ¬A c) (xa : x≠a) (ya : y≠a)
    (first : Bridge R a c) (second : Bridge R c b) :
    ¬ R x y := by
  intro e
  have P := walk_avoid_cut_right (x:=a) (y:=c) (walk_mono
    (am.1 c a x aa ax (fun e => ca (e ▸ aa)) (fun e => ca (e ▸ ax))) (fun _ z => z.2))
  have Q := walk_avoid_cut_left (x:=a) (y:=c) (walk_mono
    (bm.1 a y b by' bb ya (fun e => ba (e ▸ bb))) (fun _ z => z.2))
  have bc : WalkOn (CutEdge R a c) (fun _ => True) b c := by
    apply walk_avoid_cut_left
    refine ⟨[b,c],⟨sym second.1,trivial⟩,rfl,rfl,?_⟩
    intro z zm
    simp at zm
    rcases zm with rfl|rfl
    · exact fun eq => ba (eq ▸ bb)
    · exact fun eq => ca (eq.symm ▸ aa)
  exact first.2 (walk_trans (walk_trans P
    ⟨[x,y],⟨⟨e,fun z => xa z.1,fun z => ya z.2⟩,trivial⟩,rfl,rfl,fun _ _ => trivial⟩)
    (walk_trans Q bc))

theorem low_budget_forces_overlap_equal
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    (budget : es.length+9 < vs.length+ell)
    {A B : Vertex k n → Prop} (am : MaximalRobust G.adj A) (bm : MaximalRobust G.adj B)
    (at' : HasThree A) (bt : HasThree B)
    (as' : (insideList vs A).length<ell) (bs' : (insideList vs B).length<ell)
    (common : ∃ j, A j ∧ B j) : ∀ x, A x ↔ B x := by
  apply Classical.byContradiction
  intro different
  obtain ⟨j,aj,bj⟩ := common
  have uni : ∀ {u v}, A u → B u → A v → B v → u=v :=
    distinct_blocks_overlap_at_most_one A B am bm different
  obtain ⟨x,y,ax,by',xj,yj,color⟩ :=
    different_parts_from_away_edges G am.1 bm.1 at' bt (a:=j) (b:=j)
  have noY : ¬A y := fun ay => yj (uni ay by' aj bj)
  have noX : ¬B x := fun bx => xj (uni ax bx aj bj)
  have ne : ¬G.adj x y := by
    intro e
    have nd : ([x,y] : List (Vertex k n)).Nodup := by
      exact List.nodup_cons.mpr ⟨fun h => color (congrArg Prod.fst (List.mem_singleton.mp h)),by simp⟩
    have h := overlap_separates G.symmetric am bm.1 aj bj ax by' noY nd ⟨e,trivial⟩ rfl rfl
    simp at h
    exact h.elim (fun e => xj e.symm) (fun e => yj e.symm)
  have path := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ color ne)
  have lengths := overlap_route_bound G.symmetric am bm (inside_nd vn A) (inside_nd vn B)
    (fun z hz => inside_mem.mpr ⟨all z,hz⟩) (fun z hz => inside_mem.mpr ⟨all z,hz⟩)
    aj bj ax by' noY path
  have esize := union_blocks_edge_budget G sat hk hn vn all exactE am bm at' bt as' bs' uni
  omega

theorem large_cyclic_block_exists
    (G : HostSubgraph k n) (sat : saturated G ell) (large : 5≤ell)
    (hk : 3≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    (room : ell≤vs.length) (budget : es.length+9 < vs.length+ell) :
    ∃ B, MaximalRobust G.adj B ∧ HasThree B ∧ ell≤(insideList vs B).length := by
  apply Classical.byContradiction
  intro none
  have small : ∀ A, MaximalRobust G.adj A → HasThree A → (insideList vs A).length<ell := by
    intro A am at'
    by_cases h : (insideList vs A).length<ell
    · exact h
    · exact False.elim (none ⟨A,am,at',by omega⟩)
  obtain ⟨a,A,am,at',aa⟩ := saturated_has_cyclic_block G sat large hk hn vn all
  have k2 : 2≤k := by omega
  by_cases ext : ∃ b, ¬A b ∧ InCyclicBlock G.adj b
  · obtain ⟨b,ba,bc⟩ := ext
    obtain ⟨p,nd,ch,hp,he,_⟩ := walk_has_simple_path (host_connectivity k2 hn sat a b)
    have apart :
        ∀ P Q, MaximalRobust G.adj P → MaximalRobust G.adj Q →
          HasThree P → HasThree Q → (∃ x, P x ∧ Q x) → ∀ x, P x ↔ Q x := by
      intro P Q pm qm pt qt
      exact low_budget_forces_overlap_equal G sat k2 hn vn all exactE budget pm qm pt qt
        (small P pm pt) (small Q qm qt)
    obtain ⟨B,bm,bt,disj,s,t,sa,tb,link⟩ :=
      one_or_two_bridge_connector G sat large vn all am at' apart nd ch hp he aa ba bc
    obtain ⟨x,y,ax,by',xs,yt,color⟩ :=
      different_parts_from_away_edges G am.1 bm.1 at' bt (a:=s) (b:=t)
    have ta : ¬A t := fun z => disj t z tb
    have sb : ¬B s := disj s sa
    have ys : y≠s := fun e => sb (e ▸ by')
    have xl := inside_nd vn A
    have yl := inside_nd vn B
    have ai : ∀ z, A z → z∈insideList vs A := fun z h => inside_mem.mpr ⟨all z,h⟩
    have bi : ∀ z, B z → z∈insideList vs B := fun z h => inside_mem.mpr ⟨all z,h⟩
    have lengths : ell ≤ (insideList vs A).length+(insideList vs B).length+1 := by
      rcases link with e|⟨c,ca,cb,e1,e2⟩
      · have no := one_bridge_cross_nonedge am bm sa tb ax by' ta sb xs ys e
        have path := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ color no)
        have h := one_bridge_route_bound G.symmetric am bm xl yl ai bi ax sa by' tb ta sb e path
        omega
      · have no := two_bridge_cross_nonedge G.symmetric am bm sa tb ax by' sb ca xs ys e1 e2
        have path := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ color no)
        exact two_bridge_route_bound G.symmetric am bm xl yl ai bi ax sa by' tb sb ca cb e1 e2 path
    have bd := union_blocks_edge_budget G sat k2 hn vn all exactE am bm at' bt
      (small A am at') (small B bm bt) (fun ha hb _ _ => False.elim (disj _ ha hb))
    omega
  · have hasOutside : ∃ h, ¬A h := by
      apply Classical.byContradiction
      intro no
      have sub : ∀ {x}, x∈vs → x∈insideList vs A := by
        intro x hm
        exact inside_mem.mpr ⟨hm,Classical.byContradiction (fun h => no ⟨x,h⟩)⟩
      have bd := EdgeLists.subLength vn (inside_nd vn A) @sub
      have h := small A am at'
      omega
    obtain ⟨h,hh⟩ := hasOutside
    have walk := host_connectivity k2 hn sat h a
    obtain ⟨x,y,e,hx,hy,_,_⟩ := walk_crosses (A:=fun u => ¬A u) walk hh (fun e => e aa)
    have yy : A y := Classical.byContradiction hy
    have br : Bridge G.adj x y :=
      bridge_symm G.symmetric (noCyclic_bridge (R:=G.adj) vn all (fun e => G.symmetric e)
        (fun e he => G.partite e (congrArg Prod.fst he)) (G.symmetric e) (fun h => ext ⟨x,hx,h⟩))
    have z := bridge_contact_big G sat k2 hn vn all exactE am at' hx yy br (by omega) (by omega)
    exact none ⟨A,am,at',z⟩

#print axioms large_cyclic_block_exists

#print axioms saturated_has_cyclic_block
#print axioms one_bridge_cross_nonedge
#print axioms two_bridge_cross_nonedge
end LowerPath
end LongCyclePartite