import EvenSerialFork

namespace LongCyclePartite
namespace LowerPath

structure EvenLeg {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (Q : Skeleton G A vs es) (v : CoreV k n) (e : CoreV k n×CoreV k n) where
  u : CoreV k n
  z : CoreV k n
  p : CoreV k n
  orientation : e=(z,p) ∨ e=(p,z)
  fixed : EdgeEq v u (Q.get (.double e)).pair
  vz : Induced G.adj A v z
  zp : Induced G.adj A z p
  pu : Induced G.adj A p u
  vu : Induced G.adj A v u
  lz : LowAt (Induced G.adj A) z
  lp : LowAt (Induced G.adj A) p
  hv : ¬ LowAt (Induced G.adj A) v
  hu : ¬ LowAt (Induced G.adj A) u
  ne : v≠u
  cz : NeighborPair (Induced G.adj A) z v p
  cp : NeighborPair (Induced G.adj A) p z u
  ds : degreeAt Q.simpleEdges v=2
  dp : degreeAt Q.extraEdges v=2
  us : degreeAt Q.simpleEdges u=2
  up : degreeAt Q.extraEdges u=1

private theorem double_leg_shape {V : Type} {R : V → V → Prop}
    {z p : V} {d : ThreadEnds V} (h : LocalThread R (.double (z,p)) d) :
    R d.a z ∧ R z p ∧ R p d.b ∧ R d.a d.b ∧ LowAt R z ∧ LowAt R p ∧
      ¬LowAt R d.a ∧ ¬LowAt R d.b ∧ d.a≠d.b ∧ NeighborPair R z d.a p ∧ NeighborPair R p z d.b := by
  cases h with
  | double a b c ne l r ha hb da db sh => exact ⟨a,b,c,sh,l,r,ha,hb,ne,da,db⟩

theorem actual_tight_leg {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (Q : Skeleton G A vs es) (exactE : ExactEdges G es) (all : ∀ x, x∈vs)
    (assign : CoreV k n×CoreV k n → CoreV k n)
    (assigns : ∀ e∈doubleEdges G A es,
       assign e=(Q.get (.double e)).a ∨ assign e=(Q.get (.double e)).b)
    (slots : ∀ x∈highListOf G A vs, let p := degreeAt Q.extraEdges x
      let d := countCharges (doubleEdges G A es) assign x
      (3≤degreeAt Q.simpleEdges x ∧ p=0 ∧ d=0) ∨
      (degreeAt Q.simpleEdges x=2 ∧ p=1 ∧ d=0) ∨
      (degreeAt Q.simpleEdges x=2 ∧ p=2 ∧ d=2))
    {e : CoreV k n×CoreV k n} (em : e∈doubleEdges G A es) :
    Nonempty (EvenLeg Q (assign e) e) := by
  obtain ⟨z,p⟩ := e
  have t := Q.doubleIn z p em
  have g := Q.sound _ (Q.extraSub _ t)
  obtain ⟨za,zp,pb,ab,lz,lp,ha,hb,ne,dz,dp⟩ := double_leg_shape g
  let B := Induced G.adj A
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  rcases tight_double_slot_roles Q exactE all assign assigns slots em with
    ⟨aEq,aS,aP,bS,bP⟩|⟨bEq,bS,bP,aS,aP⟩
  · rw [aEq]
    exact ⟨⟨_,z,p,Or.inl rfl,Or.inl ⟨rfl,rfl⟩,za,zp,pb,ab,lz,lp,ha,hb,ne,dz,dp,aS,aP,bS,bP⟩⟩
  · rw [bEq]
    exact ⟨⟨_,p,z,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,sym pb,sym zp,sym za,sym ab,lp,lz,hb,ha,ne.symm,
      ⟨dp.1.symm,fun x h => (dp.2 x h).symm⟩,⟨dz.1.symm,fun x h => (dz.2 x h).symm⟩,
      bS,bP,aS,aP⟩⟩

theorem extra_has_at_most_one {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (Q : Skeleton G A vs es) {i j : ThreadKey (CoreV k n)}
    (im : i∈Q.extra) (jm : j∈Q.extra) {x : CoreV k n}
    (ia : x=(Q.get i).a ∨ x=(Q.get i).b) (ja : x=(Q.get j).a ∨ x=(Q.get j).b)
    (deg : degreeAt Q.extraEdges x=1) : i=j := by
  classical
  let sig := endsKey ∘ Q.get
  let f := fun t => x==(sig t).1 || x==(sig t).2
  have support : ∀ t∈Q.extra, (sig t).1≠(sig t).2 := by
    intro t tm ne
    have d := localThread_distinct (Q.sound t (Q.extraSub t tm))
    rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
    · exact d (a.trans (ne.trans b.symm))
    · exact d (a.trans (ne.symm.trans b.symm))
  have eq := degreeAt_filter_edges Q.extra sig x support
  change degreeAt Q.extraEdges x=(Q.extra.filter f).length at eq
  have inF : ∀ {t}, t∈Q.extra → (x=(Q.get t).a ∨ x=(Q.get t).b) → t∈Q.extra.filter f := by
    intro t tm occ
    apply List.mem_filter.mpr
    refine ⟨tm,?_⟩
    have h : x=(sig t).1 ∨ x=(sig t).2 := by
      rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
      · exact occ.elim (fun h => Or.inl (h.trans a)) (fun h => Or.inr (h.trans b))
      · exact occ.elim (fun h => Or.inr (h.trans a)) (fun h => Or.inl (h.trans b))
    simpa [f] using h
  apply Classical.byContradiction
  intro ne
  have len := two_members_length (Q.extraNd.filter f) (inF im ia) (inF jm ja) ne
  omega

theorem distinct_legs_at_same_center {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (Q : Skeleton G A vs es) (exactE : ExactEdges G es)
    {v : CoreV k n} {e f : CoreV k n×CoreV k n}
    (em : e∈doubleEdges G A es) (fm : f∈doubleEdges G A es) (ne : e≠f)
    (L : EvenLeg Q v e) (R : EvenLeg Q v f) : L.u≠R.u ∧ L.z≠R.z := by
  have B : ∀ {p : CoreV k n×CoreV k n}, p∈doubleEdges G A es → p∈es := by
    rintro ⟨x,y⟩ h
    exact (double_mem.mp h).1
  have hi : L.u≠R.u := by
    intro h
    have jp : ThreadKey.double e∈Q.extra := Q.doubleIn e.1 e.2 em
    have jq : ThreadKey.double f∈Q.extra := Q.doubleIn f.1 f.2 fm
    have U : L.u=(Q.get (.double e)).a ∨ L.u=(Q.get (.double e)).b :=
      L.fixed.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    have W : L.u=(Q.get (.double f)).a ∨ L.u=(Q.get (.double f)).b :=
      R.fixed.elim (fun q => Or.inr (h.trans q.2)) (fun q => Or.inl (h.trans q.2))
    exact ne (ThreadKey.double.inj (extra_has_at_most_one Q jp jq U W L.up))
  have low : L.z≠R.z := by
    intro h
    have rp : Induced G.adj A L.z R.p := h.symm ▸ R.zp
    have same := (L.cz.2 R.p rp).resolve_left (fun x => L.hv (x ▸ R.lp))
    rcases L.orientation with o|o <;> rcases R.orientation with q|q
    · exact ne (o.trans ((Prod.ext h same.symm).trans q.symm))
    · have h1 : (L.z,L.p)∈es := o ▸ B em
      have h2 : (L.p,L.z)∈es := by simpa [q,←h,same] using B fm
      exact exactE.2.1 _ _ h1 h2
    · have h1 : (L.p,L.z)∈es := o ▸ B em
      have h2 : (L.z,L.p)∈es := by simpa [q,←h,same] using B fm
      exact exactE.2.1 _ _ h1 h2
    · exact ne (o.trans ((Prod.ext same.symm h).trans q.symm))
  exact ⟨hi,low⟩

theorem arm_contract {V : Type} {R : V → V → Prop} {x a c : V}
    (arm : Arm R x a c) (hx : ¬LowAt R x) (ha : ¬LowAt R a) (xa : x≠a) :
    Contract R (LowAt R) x a := by
  refine ⟨hx,ha,xa,?_⟩
  rcases arm with ⟨_,f⟩|⟨l,e,f,_⟩
  · exact Or.inl f
  · exact Or.inr (Or.inl ⟨c,l,e,f⟩)

#print axioms actual_tight_leg
#print axioms distinct_legs_at_same_center
end LowerPath
end LongCyclePartite