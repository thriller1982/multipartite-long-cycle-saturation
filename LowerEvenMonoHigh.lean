import LowerEvenNoMixed

namespace LongCyclePartite
namespace LowerPath

private theorem color_of_walk_eq {V W : Type} (f : V → W)
    {ok : V → Prop} {a b : V} (walk : WalkOn (fun x y => f x=f y) ok a b) :
    f a=f b := by
  obtain ⟨p,c,h,t,pm⟩ := walk
  induction p generalizing a with
  | nil => cases h
  | cons x q ih =>
    have ae : x=a := Option.some.inj h
    subst x
    cases q with
    | nil => exact congrArg f (Option.some.inj t)
    | cons y q => exact c.1.trans (ih c.2 rfl (by simpa using t) (fun z hz => pm z (List.mem_cons_of_mem _ hz)))

theorem tight_all_high_same_part {k n ell s : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (ell4 : ell=4*s) (el : 16≤ell)
    (hk : 2≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (ht : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (large : ell≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (hasLow : ∃ t, t∈lowList G A vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (budget : es.length=vs.length+s)
    (Q : Skeleton G A vs es) (no : doubleEdges G A es=[]) :
    ∀ x∈highListOf G A vs, ∀ y∈highListOf G A vs, x.1=y.1 := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  let flag := coreHigh G A
  have sm : 5≤(insideList vs A).length := by omega
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have core : ∀ {a z b}, A a → A b → ¬LowAt B a → ¬LowAt B b → LowAt B z →
      B a z → B z b → a≠b → a.1=b.1 := by
    intro a z b aa ba ah bh lz az zb ne
    have cap : NeighborPair B z a b := by
      obtain ⟨u,v,e,f,c⟩ := lz
      refine ⟨ne,?_⟩
      intro w edge
      rcases neighbors_exhaust c (sym az) zb ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact c.2 _ edge
      · exact (c.2 _ edge).symm
    have miss : ¬G.adj a b := fun e =>
      tight_no_mixed_bundle sat ell4 el hk hn bm ht vn all large five hasLow exactE budget Q no
        az zb ⟨e,aa,ba⟩ lz ah bh
    exact degree_two_pair_same_part_in @sym (fun e => e.1) sat (by omega) az zb miss cap
      (maximal_robust_captures G.symmetric bm aa ba)
  obtain ⟨eqN,_,_,_⟩ := actual_even_slots sat ell4 el hk hn bm ht vn all large five hasLow exactE budget Q
  rw [no] at eqN
  have tight : ell=2*X.length := by simpa [X] using eqN.symm
  obtain ⟨a,am,b,bm',dif,miss⟩ := core_high_low_missing_exists bm vn all sm five hasLow
  obtain ⟨q,last,nd,h,t,ch,eb,mq⟩ := tight_missing_projects_hamilton sat bm vn all tight exactE no
    (coreHigh_iff.mpr (mem_high_list.mp am).2) (mem_low_list.mp bm').2.1
    (mem_low_list.mp bm').2.2 dif miss
  have mapC : chain (fun x y : CoreV k n => x.1=y.1) q := by
    have aux : ∀ (p : List (CoreV k n)), chain (ProperVia B flag b) p → (∀ x∈p, x∈X) →
        chain (fun x y : CoreV k n => x.1=y.1) p := by
      intro p
      induction p with
      | nil => simp [chain]
      | cons x r ih =>
        cases r with
        | nil => simp [chain]
        | cons y r =>
          intro e inside
          obtain ⟨⟨z,zf,zn,xz,zy⟩,xy⟩ := e.1
          have aX := (mem_high_list.mp (inside x (by simp))).2
          have bX := (mem_high_list.mp (inside y (by simp))).2
          exact ⟨core aX.1 bX.1 aX.2 bX.2 ((coreLow_iff xz.2.2).mp zf) xz zy xy,
            ih e.2 (fun t m => inside t (List.mem_cons_of_mem _ m))⟩
    exact aux q ch (fun x m => (mq x).mp m)
  intro x xm y ym
  exact color_of_walk_eq Prod.fst
    (walk_between_members (fun e => e.symm) mapC (fun _ _ => True.intro)
      ((mq x).mpr xm) ((mq y).mpr ym))

private theorem sum_bound_high {V : Type} (f : V → Nat) (m : Nat) (l : List V)
    (lo : ∀ x∈l,m≤f x) : m*l.length≤(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have p := lo a (by simp)
    have q := ih (fun x xm => lo x (List.mem_cons_of_mem _ xm))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem on_degree_count {V : Type} [BEq V] [LawfulBEq V] (l : List V) (m : Nat) :
    (l.map (fun _ => m)).sum = m*l.length :=
  sum_constant_roster l _ m (fun _ _ => rfl)

theorem tight_true_cubic_and_no_extra_block_rank {k n ell s : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (ell4 : ell=4*s) (el : 16≤ell)
    (hk : 2≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (ht : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (large : ell≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (hasLow : ∃ t, t∈lowList G A vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (budget : es.length=vs.length+s)
    (Q : Skeleton G A vs es) (no : doubleEdges G A es=[]) :
    ell=2*(highListOf G A vs).length ∧
    vs.length+(edgeInsideList es A).length=(insideList vs A).length+es.length ∧
    ∀ x∈highListOf G A vs, degreeAt (edgeInsideList es A) x=3 := by
  let X := highListOf G A vs
  let U := Q.simpleEdges
  let V := Q.extraEdges
  let F := edgeInsideList es A
  let I := insideList vs A
  have sm : 5≤I.length := by change ell≤I.length at large; omega
  have xn : X.Nodup := (inside_nd vn _).filter _
  obtain ⟨eqN,_,_,_⟩ := actual_even_slots sat ell4 el hk hn bm ht vn all large five hasLow exactE budget Q
  rw [no] at eqN
  have tight : ell=2*X.length := by simpa [X] using eqN.symm
  have add : ∀ x∈X, degreeAt F x=degreeAt U x+degreeAt V x := Q.degreeAdd
  have lo : ∀ x∈X, 3≤degreeAt F x := Skeleton.high_min_three bm vn sm exactE
  have total : (X.map (degreeAt F)).sum=2*(U.length+V.length) := by
    have eq : X.map (degreeAt F)=X.map (fun x => degreeAt U x+degreeAt V x) :=
      List.map_congr_left add
    rw [eq,sum_add_map,degree_sum xn U (Q.simple_support all),degree_sum xn V (Q.extra_support all)]
    omega
  have low := sum_bound_high (degreeAt F) 3 X lo
  rw [total] at low
  have lift := actual_block_rank_lower G sat hk hn ht vn all exactE
  change vs.length+F.length≤I.length+es.length at lift
  have count : F.length+X.length=U.length+V.length+I.length := by
    simpa [F,X,U,V,I,Skeleton.simpleEdges,Skeleton.extraEdges] using Q.countAdd
  have sharp : vs.length+F.length=I.length+es.length := by omega
  have eqSum : (X.map (fun _ => 3)).sum=(X.map (degreeAt F)).sum := by
    rw [on_degree_count,total]
    omega
  exact ⟨tight,sharp,fun x xm => (pointwise_from_equal_sums lo eqSum x xm).symm⟩

#print axioms tight_all_high_same_part
#print axioms tight_true_cubic_and_no_extra_block_rank
end LowerPath
end LongCyclePartite