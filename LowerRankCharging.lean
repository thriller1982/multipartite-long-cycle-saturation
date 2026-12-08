import LowerSkeletonDegrees

namespace LongCyclePartite
namespace LowerPath

private theorem two_degree_class_count {V : Type} (l : List V) (deg : V → Nat)
    (lo : ∀ v∈l, 2≤deg v) :
    l.length=(l.filter (fun x => decide (3≤deg x))).length+
      (l.filter (fun x => decide (deg x=2))).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h := lo a (by simp)
    have z := ih (fun v vm => lo v (List.mem_cons_of_mem _ vm))
    by_cases e : deg a=2
    · have h' : ¬3≤deg a := by omega
      simp [e,h']; omega
    · have h' : 3≤deg a := by omega
      simp [e,h']; omega

theorem actual_block_rank_lower {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (has : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es) :
    vs.length+(edgeInsideList es A).length≤(insideList vs A).length+es.length := by
  obtain ⟨a,_,_,aa,_⟩ := has
  have ne : insideList vs A≠[] := by
    intro z
    have m : a∈insideList vs A := inside_mem.mpr ⟨all a,aa⟩
    rw [z] at m
    cases m
  have con : ∀ a b, a∈vs → b∈vs → WalkOn G.adj (fun x => x∈vs) a b :=
    fun a b _ _ => walk_mono (host_connectivity hk hn sat a b) (fun x _ => all x)
  exact finite_rank_monotone vn exactE.1 con (fun _ _ h => (exactE.2.2 _ _).mp h)
    ne (inside_nd vn A) (edge_inside_nd exactE.1 A) (fun x _ => all x)
    (fun e h => (edge_inside_mem.mp h).1)
    (fun e h => ⟨inside_mem.mpr ⟨all _,(edge_inside_mem.mp h).2.1⟩,
      inside_mem.mpr ⟨all _,(edge_inside_mem.mp h).2.2⟩⟩)

theorem lower_actual_rank_charging {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 5≤ell)
    (hk : 2≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (ht : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (Q : Skeleton G A vs es) (exclude : Q.OnlyBadExcluded) :
    ∃ rank q b t m : Nat,
      rank+vs.length≤es.length+1 ∧ rank=q+m ∧ (highListOf G A vs).length=b+t ∧
        b+2≤2*q ∧ (doubleEdges G A es).length+2*t≤4*m := by
  classical
  let X := highListOf G A vs
  let U := Q.simpleEdges
  let V := Q.extraEdges
  let D := doubleEdges G A es
  let rs := U.length+1-X.length
  let rank := rs+V.length
  let sr := fun x => decide (degreeAt U x=2)
  let br := (X.filter (fun x => decide (3≤degreeAt U x))).length
  have nX : X.Nodup := (inside_nd vn A).filter _
  have supU := Q.simple_support all
  have supV := Q.extra_support all
  have minU : ∀ x∈X, 2≤degreeAt U x := Q.simple_min_two sat el bm vn size five
  have nU : X.length ≤ U.length := by
    have d := branch_count U minU
    rw [degree_sum nX U supU] at d
    omega
  have rU : U.length+1=X.length+rs := by omega
  have hc : br+2≤2*rs := branch_count_with_rank nX U supU minU rU
  have bc : X.length=br+(X.filter sr).length := two_degree_class_count X (degreeAt U) minU
  have rV : rank+vs.length≤es.length+1 := by
    have lift := actual_block_rank_lower G sat hk hn ht vn all exactE
    have c := Q.countAdd
    have cc : (edgeInsideList es A).length+X.length=U.length+V.length+(insideList vs A).length := by
      simpa [U,V,Skeleton.simpleEdges,Skeleton.extraEdges] using c
    omega
  let good := fun x => ¬(degreeAt U x=2 ∧ degreeAt V x=1)
  let assign := fun e : CoreV k n×CoreV k n =>
    let d := Q.get (.double e)
    if good d.a then d.a else d.b
  have worthy : ∀ e∈D, good (assign e) := by
    rintro ⟨a,b⟩ xm
    let d := Q.get (.double (a,b))
    by_cases h : good d.a
    · change good (if good d.a then d.a else d.b)
      rwa [if_pos h]
    · have g : good d.b := fun m => exclude a b xm
        ⟨(Classical.byContradiction h).1,(Classical.byContradiction h).2,m.1,m.2⟩
      change good (if good d.a then d.a else d.b)
      rwa [if_neg h]
  have loc : ∀ i∈D, assign i∈X := by
    rintro ⟨a,b⟩ im
    have m := Q.doubleIn a b im
    have t := Q.sound _ (Q.extraSub _ m)
    have h := localThread_high t
    have edge := localThread_near (fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩) t
    have one : (Q.get (.double (a,b))).a∈X := mem_high_list.mpr ⟨all _,edge.1.2.1,h.1⟩
    have two : (Q.get (.double (a,b))).b∈X := mem_high_list.mpr ⟨all _,edge.2.2.1,h.2⟩
    dsimp only [assign]
    split <;> assumption
  have dnd : D.Nodup := (edge_inside_nd exactE.1 A).filter _
  have irV : ∀ t∈Q.extra, (endsKey (Q.get t)).1≠(endsKey (Q.get t)).2 := by
    intro t tm ne
    have h := localThread_distinct (Q.sound t (Q.extraSub t tm))
    rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
    · exact h (a.trans (ne.trans b.symm))
    · exact h (a.trans (ne.symm.trans b.symm))
  have cap : ∀ x, countCharges D assign x≤degreeAt V x := by
    intro x
    exact inject_assigned_to_incident dnd assign ThreadKey.double (fun e => ThreadKey.double.inj e)
      Q.extra (endsKey ∘ Q.get) x irV (by
        rintro ⟨a,b⟩ em hx
        refine ⟨Q.doubleIn a b em,?_⟩
        have E := endsKey_ends (Q.get (.double (a,b)))
        dsimp only [assign] at hx
        split at hx <;> rcases E with ⟨e,f⟩|⟨e,f⟩
        · exact Or.inl (hx.symm.trans e)
        · exact Or.inr (hx.symm.trans e)
        · exact Or.inr (hx.symm.trans f)
        · exact Or.inl (hx.symm.trans f))
  have nz : ∀ x∈X, sr x → 1≤degreeAt V x := by
    intro x m serial
    have degree := Q.degreeAdd x m
    have three := Skeleton.high_min_three bm vn size exactE x m
    have two : degreeAt U x=2 := of_decide_eq_true serial
    change degreeAt (edgeInsideList es A) x=degreeAt U x+degreeAt V x at degree
    omega
  have zero : ∀ x∈X, sr x → degreeAt V x=1 → countCharges D assign x=0 := by
    intro x _ ser eq
    rw [countCharges_filter]
    have no : ∀ t∈D, x≠assign t := by
      intro t tm m
      have g := worthy t tm
      rw [←m] at g
      exact g ⟨of_decide_eq_true ser,eq⟩
    have empty : D.filter (fun j => x==assign j)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t mt
      obtain ⟨mm,e⟩ := List.mem_filter.mp mt
      exact no t mm (beq_iff_eq.mp e)
    simp [empty]
  have pay := parallel_charge_from_lists nX V supV sr D assign loc (fun x _ => cap x) nz zero
  exact ⟨rank,rs,br,(X.filter sr).length,V.length,rV,rfl,bc,hc,pay⟩

#print axioms actual_block_rank_lower
#print axioms lower_actual_rank_charging
end LowerPath
end LongCyclePartite