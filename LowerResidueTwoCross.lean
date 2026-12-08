import LowerResidueTwoSerial

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton

variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

def jointDegree (Q : Skeleton G A vs es) (x : CoreV k n) : Nat :=
  degreeAt Q.simpleEdges x+degreeAt Q.extraEdges x

theorem cross_direct_simple_degree (Q : Skeleton G A vs es) {x : CoreV k n}
    {L : List (CoreV k n)} (nd : L.Nodup)
    (xh : ¬LowAt (Induced G.adj A) x) (xa : A x)
    (covered : ∀ y∈L, A y ∧ ¬LowAt (Induced G.adj A) y ∧ G.adj x y) :
    L.length≤degreeAt Q.simpleEdges x := by
  let T := neighborsIn Q.simpleEdges x
  have inside : ∀ {z}, z∈L → z∈T := by
    intro z zm
    obtain ⟨az,zh,edge⟩ := covered z zm
    have ne : x≠z := fun e => G.partite edge (congrArg Prod.fst e)
    have b : Induced G.adj A x z := ⟨edge,xa,az⟩
    exact mem_neighborsIn.mpr ((Q.simpleAdj x z).mp ⟨xh,zh,ne,Or.inl b⟩)
  have low := sub_length_left_nodup nd @inside
  change L.length≤(neighborsIn Q.simpleEdges x).length at low
  rw [←degree_eq_neighborsIn Q.simple_not_loop] at low
  exact low

theorem cross_complete_if_budget_strict {ell : Nat} (sat : saturated G ell) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs)
    (exactE : ExactEdges G es)
    (bound : 2*(highListOf G A vs).length+(doubleEdges G A es).length ≤ ell) :
    ∀ x∈highListOf G A vs, ∀ y∈highListOf G A vs, x.1≠y.1 → G.adj x y := by
  classical
  intro x xm y ym ne
  by_cases e : G.adj x y
  · exact e
  · have h := actual_old_old_witness_budget sat bm vn all exactE xm ym ne e
    omega

private theorem sum_mono_roster {V : Type} (L : List V) {f g : V→Nat}
    (q : ∀ x∈L,f x≤g x) : (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have a := q x (by simp)
    have b := ih (fun y m => q y (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem excess_sum_by_rank (Q : Skeleton G A vs es)
    (all : ∀ x,x∈vs) (vn : vs.Nodup)
    (minimum : ∀ x∈highListOf G A vs,3≤Q.jointDegree x) :
    ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum+
      3*(highListOf G A vs).length =
      2*(Q.simpleEdges.length+Q.extraEdges.length) := by
  let X := highListOf G A vs
  have nd : X.Nodup := (inside_nd vn A).filter _
  have lower : (X.map (fun x => Q.jointDegree x-3)).sum+3*X.length=(X.map Q.jointDegree).sum := by
    have m : ∀ z∈X, Q.jointDegree z-3+3=Q.jointDegree z := fun z zm => by
      have b := minimum z zm
      omega
    have e := List.map_congr_left (l:=X) m
    have c : ∀ L : List (CoreV k n), (L.map (fun _ => 3)).sum=3*L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a r ih => simp [ih]; omega
    rw [←c X,←sum_add_map,e]
  rw [lower]
  unfold jointDegree
  rw [sum_add_map,degree_sum nd Q.simpleEdges (Q.simple_support all),
    degree_sum nd Q.extraEdges (Q.extra_support all)]
  omega

theorem sum_const_roster {V : Type} (g : Nat) (L : List V) :
    (L.map (fun _ => g)).sum=g*L.length := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih,Nat.mul_succ,Nat.add_comm]

theorem sum_partition_roster {V : Type} (L : List V) (g : V→Nat) (f : V→Bool) :
    ((L.filter f).map g).sum+((L.filter (fun x => !f x)).map g).sum=(L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases z : f a <;> simp [z] <;> omega

theorem cross_color_partition (Q : Skeleton G A vs es)
    (vn : vs.Nodup)
    (complete : ∀ x∈highListOf G A vs, ∀ y∈highListOf G A vs, x.1≠y.1 → G.adj x y)
    {α : CoreV k n} (ax : α∈highListOf G A vs) (degree3 : Q.jointDegree α=3)
    (hasOther : ∃ y∈highListOf G A vs,y.1≠α.1) :
    ∃ J K : List (CoreV k n),
      J=(highListOf G A vs).filter (fun x => x.1==α.1) ∧
      K=(highListOf G A vs).filter (fun x => !(x.1==α.1)) ∧
      1≤K.length ∧ K.length≤3 ∧ J.length+K.length=(highListOf G A vs).length ∧
      (∀ x∈K,J.length≤degreeAt Q.simpleEdges x) ∧
      K.length*(J.length-3)≤((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum := by
  let X := highListOf G A vs
  let f := fun x : CoreV k n => x.1==α.1
  let J := X.filter f
  let K := X.filter (fun x => !f x)
  have nd : X.Nodup := (inside_nd vn A).filter _
  have outside (x : CoreV k n) (xm : x∈K) : x∈X ∧ x.1≠α.1 := by
    have a := List.mem_filter.mp xm
    exact ⟨a.1,fun h => by simp [f,h] at a⟩
  have inside (x : CoreV k n) (xm : x∈J) : x∈X ∧ x.1=α.1 := by
    have a := List.mem_filter.mp xm
    exact ⟨a.1,beq_iff_eq.mp a.2⟩
  have xa := mem_high_list.mp ax
  have kd : K.length≤degreeAt Q.simpleEdges α := by
    apply Q.cross_direct_simple_degree (nd.filter _) xa.2.2 xa.2.1
    intro y ym
    obtain ⟨h,d⟩ := outside y ym
    have m := (mem_high_list.mp h).2
    exact ⟨m.1,m.2,complete α ax y h d.symm⟩
  have small : K.length≤3 := by unfold jointDegree at degree3; omega
  obtain ⟨y,ym,hy⟩ := hasOther
  have yk : y∈K := List.mem_filter.mpr ⟨ym,by simp [f,hy]⟩
  have kn : 1≤K.length := by cases z : K with
    | nil => rw [z] at yk; cases yk
    | cons a t => simp
  have colors : ∀ x∈K,J.length≤degreeAt Q.simpleEdges x := by
    intro x xm
    obtain ⟨xn,ne⟩ := outside x xm
    have xa := (mem_high_list.mp xn).2
    apply Q.cross_direct_simple_degree (nd.filter _) xa.2 xa.1
    intro y ym
    obtain ⟨yn,eq⟩ := inside y ym
    have m := (mem_high_list.mp yn).2
    exact ⟨m.1,m.2,complete x xn y yn (fun e => ne (e.trans eq))⟩
  let p := fun x => Q.jointDegree x-3
  have part := sum_partition_roster X p f
  change (J.map p).sum+(K.map p).sum=(X.map p).sum at part
  have cnt := sum_partition_roster X (fun _ => 1) f
  have cv : ∀ L : List (CoreV k n), (L.map (fun _ => 1)).sum=L.length := by
    intro L
    simpa using sum_const_roster 1 L
  change (J.map (fun _ => 1)).sum+(K.map (fun _ => 1)).sum=(X.map (fun _ => 1)).sum at cnt
  rw [cv,cv,cv] at cnt
  have c := sum_mono_roster K (f:=fun _ => J.length-3) (g:=p) (fun x h => by
    have a := colors x h
    change J.length-3≤degreeAt Q.simpleEdges x+degreeAt Q.extraEdges x-3
    omega)
  rw [sum_const_roster,Nat.mul_comm] at c
  exact ⟨J,K,rfl,rfl,kn,small,cnt,colors,Nat.le_trans c (by change (K.map p).sum≤(X.map p).sum; omega)⟩

theorem exists_cubic_old_of_excess (Q : Skeleton G A vs es)
    (minimum : ∀ x∈highListOf G A vs,3≤Q.jointDegree x)
    (thin : ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum<
      (highListOf G A vs).length) :
    ∃ α∈highListOf G A vs, Q.jointDegree α=3 := by
  classical
  apply Classical.byContradiction
  intro f
  have h := sum_mono_roster (highListOf G A vs) (f:=fun _ => 1) (g:=fun x => Q.jointDegree x-3)
    (fun x xm => by
      have a := minimum x xm
      have neq : Q.jointDegree x≠3 := fun e => f ⟨x,xm,e⟩
      change 1≤Q.jointDegree x-3
      omega)
  rw [sum_const_roster,Nat.one_mul] at h
  exact (Nat.not_lt_of_ge h) thin

theorem cross_same_bound (Q : Skeleton G A vs es) (vn : vs.Nodup)
    (complete : ∀ x∈highListOf G A vs, ∀ y∈highListOf G A vs, x.1≠y.1 → G.adj x y)
    (color : Fin k) {x : CoreV k n} (xm : x∈highListOf G A vs) (eq : x.1=color) :
    ((highListOf G A vs).filter (fun y => !(y.1==color))).length≤degreeAt Q.simpleEdges x := by
  have nd : (highListOf G A vs).Nodup := (inside_nd vn A).filter _
  have mx := (mem_high_list.mp xm).2
  apply Q.cross_direct_simple_degree (nd.filter _) mx.2 mx.1
  intro y ym
  obtain ⟨m,q⟩ := List.mem_filter.mp ym
  have diff : y.1≠color := fun e => by simp [e] at q
  have n := (mem_high_list.mp m).2
  exact ⟨n.1,n.2,complete x xm y m (fun e => diff (e.symm.trans eq))⟩

theorem sum_single_cost {V : Type} [BEq V] [LawfulBEq V] {X : List V}
    (nd : X.Nodup) (g : V→Nat) {x : V} (xm : x∈X) :
    g x≤(X.map g).sum := by
  have h := sum_mono_roster X (f:=fun y => g x*hit y x) (g:=g) (fun y m => by
    by_cases e : y=x
    · subst y; simp [hit]
    · simp [hit,e])
  have eq : ∀ L : List V, (L.map (fun y => g x*hit y x)).sum =
      g x*(L.map (fun y => hit y x)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  rw [eq,sum_hit_present nd xm,Nat.mul_one] at h
  exact h

theorem sum_two_cost {V : Type} [BEq V] [LawfulBEq V] {X : List V}
    (nd : X.Nodup) (g : V→Nat) {x y : V} (xm : x∈X) (ym : y∈X) (ne : x≠y) :
    g x+g y≤(X.map g).sum := by
  let f := fun z => g x*hit z x
  let h := fun z => g y*hit z y
  have b := sum_mono_roster X (f:=fun z => f z+h z) (g:=g) (fun z m => by
    by_cases a : z=x
    · subst z; simp [f,h,hit,ne]
    · by_cases a' : z=y
      · subst z; simp [f,h,hit,a]
      · simp [f,h,hit,a,a'])
  have eq (c : V) : ∀ L : List V, (L.map (fun z => g c*hit z c)).sum =
      g c*(L.map (fun z => hit z c)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  rw [sum_add_map] at b
  change (X.map (fun z => g x*hit z x)).sum+(X.map (fun z => g y*hit z y)).sum≤_ at b
  rw [eq,eq,sum_hit_present nd xm,sum_hit_present nd ym,Nat.mul_one,Nat.mul_one] at b
  exact b

theorem sum_forced_plus_hit {V : Type} [BEq V] [LawfulBEq V] {X : List V}
    (nd : X.Nodup) (g : V→Nat) (f : V→Bool) {x : V} (xm : x∈X)
    (q : ∀ y∈X, highBit f y+hit y x≤g y) :
    (X.filter f).length+1≤(X.map g).sum := by
  have h := sum_mono_roster X q
  rw [sum_add_map,sum_hit_present nd xm] at h
  have e : ∀ L : List V, (L.map (highBit f)).sum=(L.filter f).length := by
    intro L
    induction L with
    | nil => rfl
    | cons y L ih => rw [high_cons_length]; simp [ih]
  rw [e] at h
  exact h

theorem actual_double_old_pair (Q : Skeleton G A vs es) (all : ∀ x,x∈vs)
    {e : CoreV k n×CoreV k n} (em : e∈doubleEdges G A es) :
    ∃ x∈highListOf G A vs, ∃ y∈highListOf G A vs, x.1≠y.1 ∧
      1≤degreeAt Q.extraEdges x ∧ 1≤degreeAt Q.extraEdges y ∧
      x=(Q.get (.double e)).a ∧ y=(Q.get (.double e)).b := by
  let f := Q.get (.double e)
  have extra := Q.doubleIn e.1 e.2 em
  have s := Q.sound _ (Q.extraSub _ extra)
  have edge {t} (h : LocalThread (Induced G.adj A) (.double e) t) :
      Induced G.adj A t.a t.b := by cases h; assumption
  have b := edge s
  have high := localThread_high s
  exact ⟨f.a,mem_high_list.mpr ⟨all _,b.2.1,high.1⟩,f.b,
    mem_high_list.mpr ⟨all _,b.2.2,high.2⟩,G.partite b.1,
    Q.touches_gives_positive extra (Or.inl rfl), Q.touches_gives_positive extra (Or.inr rfl),rfl,rfl⟩

#print axioms actual_double_old_pair
#print axioms sum_two_cost
#print axioms sum_forced_plus_hit
#print axioms cross_color_partition
#print axioms exists_cubic_old_of_excess
#print axioms cross_direct_simple_degree
#print axioms cross_complete_if_budget_strict
#print axioms excess_sum_by_rank
end Skeleton
end LowerPath
end LongCyclePartite
