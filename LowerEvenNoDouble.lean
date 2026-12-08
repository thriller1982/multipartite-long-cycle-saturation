import EvenLegs

namespace LongCyclePartite
namespace LowerPath

theorem tight_no_double_threads {k n ell s : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell)
    (ell4 : ell=4*s) (el : 16≤ell)
    (hk : 2≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (ht : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (large : ell≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (hasLow : ∃ t, t∈lowList G A vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (budget : es.length=vs.length+s)
    (Q : Skeleton G A vs es) :
    (doubleEdges G A es)=[] := by
  classical
  let B := Induced G.adj A
  let R := Contract B (LowAt B)
  let X := highListOf G A vs
  let D := doubleEdges G A es
  change D=[]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e em
  obtain ⟨_,assign,assigns,slots⟩ := actual_even_slots sat ell4 el hk hn bm ht vn all large five hasLow exactE budget Q
  obtain ⟨L⟩ := actual_tight_leg Q exactE all assign assigns slots em
  let v := assign e
  have xV : v∈X := mem_high_list.mpr ⟨all v,L.vz.2.1,L.hv⟩
  let T := D.filter (fun t => v==assign t)
  have lengthT : T.length=2 := by
    have d := slots v xV
    have ev : degreeAt Q.extraEdges v=2 := L.dp
    have h : countCharges D assign v=2 := by
      rcases d with ⟨_,s,dc⟩|⟨_,s,dc⟩|⟨_,_,a⟩
      · change degreeAt Q.extraEdges v=0 at s
        rw [ev] at s
        omega
      · change degreeAt Q.extraEdges v=1 at s
        rw [ev] at s
        omega
      · exact a
    simpa [T,countCharges_filter] using h
  have dnd : D.Nodup := (edge_inside_nd exactE.1 A).filter _
  obtain ⟨f,tf,nf⟩ := exists_outside_roster (r:=[e]) (dnd.filter (fun t => v==assign t)) (by
    change ([e] : List (CoreV k n×CoreV k n)).length<T.length
    rw [lengthT]; simp)
  obtain ⟨fm,vf⟩ := List.mem_filter.mp tf
  have eq : assign f=v := (beq_iff_eq.mp vf).symm
  obtain ⟨W0⟩ := actual_tight_leg Q exactE all assign assigns slots fm
  have W : EvenLeg Q v f := eq ▸ W0
  have ef : e≠f := fun h => nf (by simp [h])
  obtain ⟨uw,pq⟩ := distinct_legs_at_same_center Q exactE em fm ef L W
  let u := L.u
  let w := W.u
  have uv : u≠v := L.ne.symm
  have vw : v≠w := W.ne
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have rsym : ∀ {i j}, R i j → R j i := contract_symm @sym
  have size : 5≤(insideList vs A).length := by omega
  have uV : R u v := ⟨L.hu,L.hv,uv,Or.inl (sym L.vu)⟩
  have vW : R v w := ⟨W.hv,W.hu,vw,Or.inl W.vu⟩
  have left : ThreadKey.double e∈Q.extra := Q.doubleIn e.1 e.2 em
  have right : ThreadKey.double f∈Q.extra := Q.doubleIn f.1 f.2 fm
  have fe : EdgeEq u v (Q.get (.double e)).pair :=
    L.fixed.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
  have ff : EdgeEq w v (Q.get (.double f)).pair :=
    W.fixed.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
  obtain ⟨a,c,au,av,aa,la,cv,cp,uc,arm,capU⟩ := bad_end_arm sat (by omega) bm vn all size five exactE Q
    (sym L.pu) (sym L.zp) (sym L.vz) (sym L.vu) L.lp L.lz L.hu L.hv left fe L.us L.up
  obtain ⟨b,d,bw,bv,ba,lb,dv,dt,wd,other,capW⟩ := bad_end_arm sat (by omega) bm vn all size five exactE Q
    (sym W.pu) (sym W.zp) (sym W.vz) (sym W.vu) W.lp W.lz W.hu W.hv right ff W.us W.up
  have uA := arm_contract arm L.hu la au.symm
  have wB := arm_contract other W.hu lb bw.symm
  have onlyU := simple_two_exhaust Q L.us uV uA av.symm
  have onlyV := simple_two_exhaust Q L.ds (rsym uV) vW uw
  have onlyW := simple_two_exhaust Q W.us (rsym vW) wB bv.symm
  have rrob := actual_contracted_robust sat (by omega) bm (inside_nd vn A)
    (fun _ m => (inside_mem.mp m).2) size
  have xn : X.Nodup := (inside_nd vn A).filter _
  obtain ⟨aw,bu,ab⟩ := serial_run_distinct_ports rrob xn
    (fun _ m => (mem_high_list.mp m).2) five ⟨L.vu.2.2,L.hu⟩
    uv uw vw au av bw bv uA wB @rsym onlyU onlyV onlyW
  have noVA : ¬G.adj a v := by
    intro e
    have q : R v a := ⟨L.hv,la,av.symm,Or.inl ⟨G.symmetric e,L.vz.2.1,aa⟩⟩
    exact (onlyV a q).elim au aw
  have noWA : ¬G.adj a w := by
    intro e
    have q : R w a := ⟨W.hu,la,aw.symm,Or.inl ⟨G.symmetric e,W.vu.2.2,aa⟩⟩
    exact (onlyW a q).elim av ab
  have vv : degreeAt (edgeInsideList es A) v=4 := by
    have dg := Q.degreeAdd v xV
    change degreeAt (edgeInsideList es A) v=
      degreeAt Q.simpleEdges v+degreeAt Q.extraEdges v at dg
    rw [dg,L.ds,L.dp]
  have ul {z} (h : LowAt B z) : u≠z := by
    intro eq
    subst z
    exact L.hu h
  have wl {z} (h : LowAt B z) : w≠z := by
    intro eq
    subst z
    exact W.hu h
  have nl : ([u,L.z,w,W.z] : List (CoreV k n)).Nodup := by
    simp [uw,pq,ul L.lz,ul W.lz,wl W.lz,(wl L.lz).symm]
  have allv : ∀ x∈[u,L.z,w,W.z], B v x := by
    intro x m
    simp at m
    rcases m with h|h|h|h
    · exact h.symm ▸ L.vu
    · exact h.symm ▸ L.vz
    · exact h.symm ▸ W.vu
    · exact h.symm ▸ W.vz
  have en : (edgeInsideList es A).Nodup := edge_inside_nd exactE.1 A
  have orE : ∀ a b, (a,b)∈edgeInsideList es A → (b,a)∉edgeInsideList es A :=
    fun a b ha hb => exactE.2.1 _ _ (edge_inside_mem.mp ha).1 (edge_inside_mem.mp hb).1
  have nr : ∀ e∈edgeInsideList es A, e.1≠e.2 := by
    rintro ⟨a,b⟩ em e
    have h := (induced_edges_complete exactE A _ _).mpr (Or.inl em)
    exact G.partite h.1 (congrArg Prod.fst e)
  have capV : ∀ t, B v t → t=u ∨ t=L.z ∨ t=w ∨ t=W.z := by
    intro x e
    simpa using degree_roster_exhaust en orE nr (induced_edges_complete exactE A) nl allv vv x e
  have lcp : NeighborPair B L.p u L.z := ⟨L.cp.1.symm,fun x e => (L.cp.2 x e).symm⟩
  have lcz : NeighborPair B L.z L.p v := ⟨L.cz.1.symm,fun x e => (L.cz.2 x e).symm⟩
  exact serial_double_fork_impossible sat el bm (sym L.pu) (sym L.zp) (sym L.vz) (sym L.vu)
    W.vz W.zp W.pu W.vu au av aw uv uw vw aa la W.hu cv arm capU capV lcp lcz W.cz W.cp noVA noWA

#print axioms tight_no_double_threads
end LowerPath
end LongCyclePartite