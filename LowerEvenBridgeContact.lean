import LowerEvenBridgeRank

namespace LongCyclePartite
namespace LowerPath

private theorem prefix_bridge_chain {V : Type} {R : V → V → Prop} {A : V → Prop}
    (outside : ∀ {a b}, R a b → ¬(A a ∧ A b) → Bridge R a b)
    (l : List V) {b : V} (old : chain R (l++[b]))
    (openL : ∀ z∈l, ¬A z) :
    chain (Bridge R) (l++[b]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨outside old.1 (fun h => openL a (by simp) h.1),trivial⟩
    | cons c t =>
      exact ⟨outside old.1 (fun h => openL a (by simp) h.1),ih old.2
        (fun z hz => openL z (List.mem_cons_of_mem _ hz))⟩

private theorem short_bridge_list {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (el : 5≤ell)
    (p : List (CoreV k n)) (pn : p.Nodup) (c : chain (Bridge G.adj) p) : p.length≤3 := by
  rcases p with _|⟨a,_|⟨b,_|⟨z,_|⟨w,r⟩⟩⟩⟩
  · simp
  · simp
  · simp
  · simp
  · have eq : a::b::z::w::r=[a,b,z,w]++r := rfl
    have nd := (List.pairwise_append.mp (eq ▸ pn)).1
    exact False.elim (three_bridges_impossible G sat el nd c.1 c.2.1 c.2.2.1)

theorem third_vertex_bridge_contact {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (el : 5≤ell)
    (hk : 2≤k) (hn : 0<n)
    {A : CoreV k n → Prop} {x a : CoreV k n} (aa : A a)
    (third : ∀ y, A y → x.1≠y.1)
    (out : ∀ {i j}, G.adj i j → ¬(A i ∧ A j) → Bridge G.adj i j) :
    ∃ b, A b ∧ Bridge G.adj x b := by
  have xa : ¬A x := fun h => third x h rfl
  obtain ⟨p,pn,pc,ph,pt,_⟩ := walk_has_simple_path (host_connectivity hk hn sat x a)
  obtain ⟨l,r,b,pEq,notNot,outL⟩ := split_first_bad (fun t => ¬A t)
    ⟨a,getLast_mem pt,fun n => n aa⟩
  have ba : A b := Classical.byContradiction notNot
  let q := l++[b]
  have eq : p=q++r := by simp [pEq,q,List.append_assoc]
  have nd : q.Nodup := (List.pairwise_append.mp (eq ▸ pn)).1
  have raw : chain G.adj q := chain_left _ _ (eq ▸ pc)
  have ch : chain (Bridge G.adj) q := prefix_bridge_chain @out l raw outL
  have st : q.head?=some x := by
    cases l with
    | nil => exact (by simpa [pEq,q] using ph)
    | cons a t => exact (by simpa [pEq,q] using ph)
  have en : q.getLast?=some b := by simp [q,List.getLast?_append]
  have sz := short_bridge_list G sat el q nd ch
  by_cases lt : 3≤q.length
  · exact False.elim (third b ba (short_bridge_ends_same G sat nd ch st en lt (by omega)))
  have two : 2≤q.length := by
    by_cases small : q.length<2
    · generalize P : q=m at st en small
      cases m with
      | nil => cases st
      | cons a t =>
        cases t with
        | nil =>
          have ax : a=x := Option.some.inj st
          have ab : a=b := Option.some.inj en
          exact False.elim (xa ((ab.symm.trans ax) ▸ ba))
        | cons z r => simp at small; omega
    · omega
  generalize Q : q=p' at st en ch sz lt two
  cases p' with
  | nil => cases st
  | cons c t =>
    have ex : c=x := Option.some.inj st
    subst c
    cases t with
    | nil => simp at two
    | cons d t =>
      cases t with
      | nil =>
        have db : d=b := Option.some.inj en
        subst d
        exact ⟨b,ba,ch.1⟩
      | cons r t => simp at lt

theorem bridge_contact_missing_path {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {x b y : CoreV k n} (xo : ¬A x) (ba : A b) (ya : A y)
    (bridge : Bridge G.adj x b) (different : x.1≠y.1) (yb : y≠b)
    (el : 3≤ell) :
    longPath (Induced G.adj A) (ell-1) b y := by
  have no : ¬G.adj x y := by
    intro e
    have xy : x≠y := fun e => different (congrArg Prod.fst e)
    have nd : ([x,y] : List (CoreV k n)).Nodup := by simp [xy]
    exact yb (bridge_contact_captures_tail G.symmetric bm xo ba ya bridge nd
      ⟨e,trivial⟩ rfl).1
  obtain ⟨p,nd,ch,h,t,len⟩ := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ different no)
  cases p with
  | nil => cases h
  | cons a r =>
    have ea : a=x := Option.some.inj h
    subst a
    cases r with
    | nil => simp at len; omega
    | cons z r =>
      obtain ⟨eq,inside⟩ := bridge_contact_captures_tail G.symmetric bm xo ba ya bridge nd ch t
      subst z
      exact ⟨b::r,(List.nodup_cons.mp nd).2,chain_induced _ ch.2 inside,rfl,by simpa using t,
        by simp at len ⊢; omega⟩

#print axioms third_vertex_bridge_contact
#print axioms bridge_contact_missing_path
end LowerPath
end LongCyclePartite