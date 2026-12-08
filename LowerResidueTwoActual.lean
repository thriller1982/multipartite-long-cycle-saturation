import LowerEvenOuterGate
import LowerResidueTwoBudget

namespace LongCyclePartite
namespace LowerPath

theorem path_budget_both_old {V : Type} [BEq V] [LawfulBEq V] {R : V → V → Prop}
    {D : Nat} {tag : V → V → Option (Fin D)} {high : V → Bool}
    (determinate : ∀ {a b x y j}, tag a b = some j → tag x y = some j →
      (a=x ∧ b=y) ∨ (a=y ∧ b=x))
    (loc : ∀ {x y}, R x y → 1 ≤ highBit high x + highBit high y + labelBit tag x y)
    {xs : List V} (xn : xs.Nodup) (covers : ∀ x, high x → x ∈ xs)
    {ell : Nat} {u v : V} (hu : high u) (hv : high v) (route : longPath R ell u v) :
    ∃ p : List V, p.Nodup ∧ chain R p ∧ p.head?=some u ∧ p.getLast?=some v ∧
      ell≤p.length ∧ p.length+1≤2*(p.filter high).length+(routeLabels tag p).length ∧
      (p.filter high).length≤xs.length ∧ (routeLabels tag p).length≤D := by
  obtain ⟨p,nd,ch,hs,he,len⟩ := route
  cases p with
  | nil => cases hs
  | cons a q =>
    simp at hs
    subst a
    have h := route_balance loc ch he
    have m := EdgeLists.subLength ((nd : (u::q).Nodup).filter high) xn
      (fun {x} hm => covers x (List.mem_filter.mp hm).2)
    have d := EdgeLists.subLength (labels_nodup determinate nd) (Alternating.enum_nodup D)
      (fun {j} _ => Alternating.enum_mem j)
    simp only [Alternating.enum_length] at d
    have ub : highBit high u = 1 := by simp [highBit,hu]
    have vb : highBit high v = 1 := by simp [highBit,hv]
    exact ⟨u::q,nd,ch,rfl,he,len,by omega,m,d⟩

theorem actual_residue_two_large {k n s : Nat}
    (G : HostSubgraph k n) (sat : saturated G (4*s+2))
    (hs : 4≤s) (hk : 3≤k) (hn : 0<n)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (room : 4*s+2≤vs.length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (budget : es.length=vs.length+s+1) :
    ∃ (A : CoreV k n → Prop), MaximalRobust G.adj A ∧ HasThree A ∧
      4*s+2≤(insideList vs A).length ∧ 5≤(highListOf G A vs).length ∧
      (∃ t, t∈lowList G A vs) ∧ Nonempty (Skeleton G A vs es) := by
  have tight : es.length+9 < vs.length+(4*s+2) := by omega
  obtain ⟨A,bm,ht,large⟩ := large_cyclic_block_exists G sat (by omega) hk hn vn all exactE room tight
  have five : 5≤(highListOf G A vs).length := by
    apply Classical.byContradiction
    intro w
    have d := large_block_dense_strict G sat (by omega) hn (by omega) vn all exactE bm ht large
      (Or.inl (by omega))
    omega
  have lo : ∃ t, t∈lowList G A vs := by
    apply Classical.byContradiction
    intro no
    have dense : ∀ x, A x → ¬ LowAt (Induced G.adj A) x := fun x a l =>
      no ⟨x,mem_low_list.mpr ⟨all x,a,l⟩⟩
    have d := large_block_dense_strict G sat (by omega) hn (by omega) vn all exactE bm ht large (Or.inr dense)
    omega
  let v : CoreV k n := (⟨0,by omega⟩,⟨0,hn⟩)
  exact ⟨A,bm,ht,large,five,lo,actual_skeleton sat (by omega) bm vn all (by omega) exactE v⟩

theorem actual_old_old_witness_budget {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    {x y : CoreV k n} (xm : x∈highListOf G A vs) (ym : y∈highListOf G A vs)
    (diff : x.1≠y.1) (missing : ¬G.adj x y) :
    ell+1≤2*(highListOf G A vs).length+(doubleEdges G A es).length := by
  classical
  let B := Induced G.adj A
  let X := highListOf G A vs
  let xflag := fun x => decide (A x) && blockHigh B x
  have xn : X.Nodup := (inside_nd vn _).filter _
  have xall : ∀ x, xflag x → x∈X := by
    intro x h
    have m : A x ∧ ¬LowAt B x := by simpa [xflag,blockHigh_iff] using h
    exact mem_high_list.mpr ⟨all x,m.1,m.2⟩
  have xselect : ∀ x∈X, xflag x := by
    intro x m
    obtain ⟨_,ha,hi⟩ := mem_high_list.mp m
    simp [xflag,ha,blockHigh_iff,hi]
  have p := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff missing)
  have q := maximal_robust_captures G.symmetric bm (mem_high_list.mp xm).2.1 (mem_high_list.mp ym).2.1 p
  have tagging : ∀ {a b}, B a b → 1 ≤ highBit xflag a+highBit xflag b+
      labelBit (doubleTag (doubleEdges G A es)) a b := by
    intro a b e
    simpa [highBit,xflag,e.2.1,e.2.2] using doubleTag_cover_edge exactE e
  obtain ⟨p,pn,pc,ph,pt,len,fb,gb,hb⟩ :=
    path_budget_both_old doubleTag_unique_pair @tagging xn xall (xselect x xm) (xselect y ym) q
  change (p.filter xflag).length≤(highListOf G A vs).length at gb
  omega

private theorem excess_account_over {V : Type} (L : List V) (f : V → Nat)
    (lo : ∀ x∈L, 3≤f x) :
    (L.map (fun x => f x-3)).sum+3*L.length=(L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have one := lo x (by simp)
    have two := ih (fun a hm => lo a (List.mem_cons_of_mem _ hm))
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

theorem residue_two_charge_bridge {k n s : Nat}
    {G : HostSubgraph k n} (sat : saturated G (4*s+2))
    (hk : 3≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (ht : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (low : ∃ t, t∈lowList G A vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (budget : es.length=vs.length+s+1)
    (Q : Skeleton G A vs es)
    (assign : CoreV k n×CoreV k n → CoreV k n)
    (into : ∀ e∈doubleEdges G A es, assign e∈highListOf G A vs)
    (valid : ∀ x∈highListOf G A vs,
      ResidueTwo.allowed (degreeAt Q.simpleEdges x) (degreeAt Q.extraEdges x)
        (countCharges (doubleEdges G A es) assign x)) :
    ∃ t δ : Nat,
      (highListOf G A vs).length+t=2*s+2 ∧
      2*t=(doubleEdges G A es).length+δ ∧ δ≤2 ∧
      (doubleEdges G A es).length≤3*δ ∧
      (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length ∧
      ((doubleEdges G A es).length=3*δ → ∀ x∈highListOf G A vs,
        let p := degreeAt Q.extraEdges x
        let u := degreeAt Q.simpleEdges x
        let d := countCharges (doubleEdges G A es) assign x
        (d=0 ∧ u+p=3) ∨ (d=3 ∧ u=2 ∧ p=3)) := by
  classical
  let X := highListOf G A vs
  let D := doubleEdges G A es
  let f := fun x => degreeAt Q.simpleEdges x+degreeAt Q.extraEdges x
  have nd : X.Nodup := (inside_nd vn _).filter _
  let entry (x : CoreV k n) : ResidueTwo.Slot :=
    if h : x∈X then ⟨_,_,_,valid x h⟩ else ⟨3,0,0,by simp [ResidueTwo.allowed]⟩
  let L := X.map entry
  have use {x : CoreV k n} (m : x∈X) :
      (entry x).got=countCharges D assign x ∧ (entry x).extra=f x-3 := by
    simp [entry,m,ResidueTwo.Slot.extra,D,f]
  have cd : (L.map ResidueTwo.Slot.got).sum=D.length := by
    unfold L
    rw [List.map_map]
    have e := List.map_congr_left (l:=X) (fun x h => (use h).1)
    change (X.map (fun x => (entry x).got)).sum=D.length
    rw [e]
    exact charges_sum nd into
  let t := (L.map ResidueTwo.Slot.extra).sum
  have ed : t+3*X.length=2*(Q.simpleEdges.length+Q.extraEdges.length) := by
    have a : (X.map f).sum=2*(Q.simpleEdges.length+Q.extraEdges.length) := by
      simp only [f]
      rw [sum_add_map,degree_sum nd Q.simpleEdges (Q.simple_support all),
        degree_sum nd Q.extraEdges (Q.extra_support all)]
      omega
    rw [←a]
    have b := excess_account_over X f (fun x xm => by
      have e := Q.degreeAdd x xm
      change degreeAt (edgeInsideList es A) x=f x at e
      rw [←e]
      exact Skeleton.high_min_three bm vn size exactE x xm)
    unfold t L
    rw [List.map_map]
    have e := List.map_congr_left (l:=X) (fun x h => (use h).2)
    change (X.map (fun x => (entry x).extra)).sum+3*X.length=(X.map f).sum
    rw [e]
    exact b
  have sum := ResidueTwo.account_sum L
  have allowed := ResidueTwo.charge_sum L
  rw [cd] at sum allowed
  change 2*t=D.length+(L.map ResidueTwo.Slot.slack).sum+2*(L.map ResidueTwo.Slot.highExtra).sum at sum
  have ww := actual_block_witness_budget sat bm vn all size exactE five low
  change 4*s+2≤2*X.length+D.length at ww
  have ec : (edgeInsideList es A).length+X.length =
      Q.simpleEdges.length+Q.extraEdges.length+(insideList vs A).length := by
    simpa [Skeleton.simpleEdges,Skeleton.extraEdges,X] using Q.countAdd
  have rn := actual_block_rank_lower G sat (by omega) hn ht vn all exactE
  have ze : X.length+t=2*s+2 := by omega
  have rr : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length := by omega
  let δ := 2*t-D.length
  have bb : 2*t=D.length+δ := by dsimp [δ]; omega
  have δb : δ≤2 := by dsimp [δ]; omega
  have db : D.length≤3*δ := by dsimp [δ]; omega
  refine ⟨t,δ,ze,bb,δb,db,rr,?_⟩
  intro eq x xm
  have lm : entry x∈L := List.mem_map_of_mem _ xm
  have res := ResidueTwo.tight_global L D.length t δ cd rfl bb eq (entry x) lm
  simpa [entry,xm,D,ResidueTwo.Slot.got,ResidueTwo.Slot.simple,ResidueTwo.Slot.parallel] using res

#print axioms residue_two_charge_bridge
#print axioms path_budget_both_old
#print axioms actual_residue_two_large
#print axioms actual_old_old_witness_budget
end LowerPath
end LongCyclePartite
