import LowerBadArms

namespace LongCyclePartite
namespace LowerPath

private theorem left_arm_color {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 7≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {u z w v a b c d : CoreV k n}
    (uz : Induced G.adj A u z) (zw : Induced G.adj A z w)
    (wv : Induced G.adj A w v) (uv : Induced G.adj A u v)
    (lz : LowAt (Induced G.adj A) z) (lw : LowAt (Induced G.adj A) w)
    (la : ¬ LowAt (Induced G.adj A) a) (ab : a≠b) (au : a≠u) (av : a≠v) (cv : c≠v)
    (aa : A a)
    (arm : Arm (Induced G.adj A) u a c) (other : Arm (Induced G.adj A) v b d)
    (capU : ∀ t, Induced G.adj A u t → t=v ∨ t=z ∨ t=c)
    (capV : ∀ t, Induced G.adj A v t → t=u ∨ t=w ∨ t=d)
    (dz : NeighborPair (Induced G.adj A) z u w)
    (dw : NeighborPair (Induced G.adj A) w z v) : a.1=v.1 := by
  let B := Induced G.adj A
  let I := [a,u,z,w,v,c]
  have sym : ∀ {x y}, B x y → B y x := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have aw : a≠w := fun e => la (e.symm ▸ lw)
  have vu : v≠u := fun h => G.partite uv.1 (congrArg Prod.fst h.symm)
  have no : ¬G.adj a v := by
    intro e
    rcases capV a ⟨G.symmetric e,wv.2.2,aa⟩ with e|e|e
    · exact au e
    · exact aw e
    · rcases other with ⟨f,_⟩|⟨f,_,_,_⟩
      · exact ab (e.trans f)
      · exact la (e.symm ▸ f)
  have ports : ∀ {i j}, B i j → i∈I → j∉I → i=a ∨ i=v := by
    intro i j e im jm
    have ban : ¬(j=a ∨ j=u ∨ j=z ∨ j=w ∨ j=v ∨ j=c) := by simpa [I] using jm
    simp [I] at im
    rcases im with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · rcases capU j e with h|h|h <;> exact False.elim (jm (by simp [I,h]))
    · rcases dz.2 j e with h|h <;> exact False.elim (jm (by simp [I,h]))
    · rcases dw.2 j e with h|h <;> exact False.elim (jm (by simp [I,h]))
    · exact Or.inr rfl
    · rcases arm with ⟨f,_⟩|⟨_,_,_,dg⟩
      · exact Or.inl f
      · rcases dg.2 j e with h|h <;> exact False.elim (jm (by simp [I,h]))
  rcases arm with ⟨_,uA⟩|⟨cl,uc,ca,_⟩
  · exact two_port_missing_same_part sat bm aa wv.2.2 (I:=I) (r:=[u])
      (by simp [I]) (by simp [I]) (fun h => ports h)
      (by simp) (by simp [au]) (by simp [vu])
      ⟨sym uA,uv,trivial⟩ (by simp [I]) (by omega) (by simp [I]; omega) no
  · have ac : a≠c := fun e => la (e.symm ▸ cl)
    have cu : c≠u := fun h => G.partite uc.1 (congrArg Prod.fst h.symm)
    exact two_port_missing_same_part sat bm aa wv.2.2 (I:=I) (r:=[c,u])
      (by simp [I]) (by simp [I]) (fun h => ports h)
      (by simp [cu]) (by simp [ac,au]) (by simp [cv.symm,vu])
      ⟨sym ca,sym uc,uv,trivial⟩ (by simp [I]) (by omega) (by simp [I]; omega) no

private theorem arm_forced_direct {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 4≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {u a c : CoreV k n} (arm : Arm (Induced G.adj A) u a c)
    (diff : u.1≠a.1) : Induced G.adj A u a := by
  rcases arm with ⟨_,r⟩|⟨_,uc,ca,h⟩
  · exact r
  · have g : G.adj u a := by
      apply Classical.byContradiction
      intro no
      have sym : ∀ {x y}, Induced G.adj A x y → Induced G.adj A y x :=
        fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
      exact diff (degree_two_pair_same_part_in sym (fun e => e.1) sat el uc ca no h
        (maximal_robust_captures G.symmetric bm uc.2.1 ca.2.2))
    exact ⟨g,uc.2.1,ca.2.2⟩

private theorem arms_different_outer {k n : Nat}
    {G : HostSubgraph k n}
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {X : List (CoreV k n)} (xnd : X.Nodup)
    (inX : ∀ x∈X, A x ∧ ¬LowAt (Induced G.adj A) x) (five : 5≤X.length)
    {u z w v a b c d : CoreV k n}
    (uz : Induced G.adj A u z) (lz : LowAt (Induced G.adj A) z)
    (lw : LowAt (Induced G.adj A) w) (au : a≠u)
    (arm : Arm (Induced G.adj A) u a c) (other : Arm (Induced G.adj A) v b d)
    (capU : ∀ t, Induced G.adj A u t → t=v ∨ t=z ∨ t=c)
    (capV : ∀ t, Induced G.adj A v t → t=u ∨ t=w ∨ t=d)
    (dz : NeighborPair (Induced G.adj A) z u w)
    (dw : NeighborPair (Induced G.adj A) w z v) : a≠b := by
  let B := Induced G.adj A
  intro eq
  subst b
  obtain ⟨q,qm,qn⟩ := exists_outside_roster (r:=[a,u,v]) xnd (by simp; omega)
  obtain ⟨qa,qh⟩ := inX q qm
  have qo : q≠a ∧ q≠u ∧ q≠v :=
    ⟨fun h => qn (by simp [h]),fun h => qn (by simp [h]),fun h => qn (by simp [h])⟩
  have qz : q≠z := fun h => qh (h.symm ▸ lz)
  have qw : q≠w := fun h => qh (h.symm ▸ lw)
  have qc : q≠c := by
    rcases arm with ⟨f,_⟩|⟨f,_,_,_⟩
    · exact fun h => qo.1 (h.trans f)
    · exact fun h => qh (h.symm ▸ f)
  have qd : q≠d := by
    rcases other with ⟨f,_⟩|⟨f,_,_,_⟩
    · exact fun h => qo.1 (h.trans f)
    · exact fun h => qh (h.symm ▸ f)
  let S := fun x => x∈[u,z,w,v,c,d] ∧ x≠a
  refine robust_closed_after_delete (S:=S) bm.1 uz.2.1 qa au.symm qo.1
    ⟨by simp,au.symm⟩ (by simp [S,qo.2.1,qo.2.2,qz,qw,qc,qd]) ?_
  intro x y ⟨xm,xa⟩ xy ya
  refine ⟨?_,ya⟩
  simp at xm
  rcases xm with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases capU y xy with h|h|h <;> simp [h]
  · rcases dz.2 y xy with h|h <;> simp [h]
  · rcases dw.2 y xy with h|h <;> simp [h]
  · rcases capV y xy with h|h|h <;> simp [h]
  · rcases arm with ⟨e,_⟩|⟨_,_,_,dp⟩
    · exact False.elim (xa e)
    · have uu := (dp.2 y xy).resolve_right ya
      simp [uu]
  · rcases other with ⟨e,_⟩|⟨_,_,_,dp⟩
    · exact False.elim (xa e)
    · have vv := (dp.2 y xy).resolve_right ya
      simp [vv]

theorem exclude_actual_bad_ports {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 7≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (Q : Skeleton G A vs es) :
    Q.OnlyBadExcluded := by
  intro z w jmem
  let t := ThreadKey.double (z,w)
  let e := Q.get t
  change ¬(degreeAt Q.simpleEdges e.a=2 ∧ degreeAt Q.extraEdges e.a=1 ∧
        degreeAt Q.simpleEdges e.b=2 ∧ degreeAt Q.extraEdges e.b=1)
  intro ⟨su,sup,sv,svp⟩
  let u := e.a
  let v := e.b
  have fm : t∈Q.extra := Q.doubleIn z w jmem
  have sh := Q.sound _ (Q.extraSub _ fm)
  let B := Induced G.adj A
  have shape {e : ThreadEnds (CoreV k n)} (h : LocalThread B (.double (z,w)) e) :
      B e.a z ∧ B z w ∧ B w e.b ∧ B e.a e.b ∧ LowAt B z ∧ LowAt B w ∧
      ¬LowAt B e.a ∧ ¬LowAt B e.b ∧ e.a≠e.b ∧
        NeighborPair B z e.a w ∧ NeighborPair B w z e.b := by
    cases h with
    | double a b c ne l r ha hb da db sh => exact ⟨a,b,c,sh,l,r,ha,hb,ne,da,db⟩
  obtain ⟨uz,zw,wv,uv,lz,lw,hu,hv,uvne,dz,dw⟩ := shape sh
  change B u z at uz
  change B w v at wv
  change B u v at uv
  change ¬LowAt B u at hu
  change ¬LowAt B v at hv
  change u≠v at uvne
  change NeighborPair B z u w at dz
  change NeighborPair B w z v at dw
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have same : EdgeEq u v (Q.get t).pair := Or.inl ⟨rfl,rfl⟩
  have flip : EdgeEq v u (Q.get t).pair := Or.inr ⟨rfl,rfl⟩
  obtain ⟨a,c,au,av,aa,la,cv,cz,uc,arm,capU⟩ :=
    bad_end_arm sat (by omega) bm vn all size five exactE Q uz zw wv uv lz lw hu hv fm same su sup
  obtain ⟨b,d,bv,bu,ba,lb,du,dw',vd,other,capV⟩ :=
    bad_end_arm sat (by omega) bm vn all size five exactE Q (sym wv) (sym zw) (sym uz) (sym uv)
      lw lz hv hu fm flip sv svp
  have ab := arms_different_outer bm ((inside_nd vn _).filter (blockHigh B))
    (fun _ m => (mem_high_list.mp m).2) five uz lz lw au arm other capU capV dz dw
  have aColor := left_arm_color sat el bm uz zw wv uv lz lw la ab au av cv aa arm other capU capV dz dw
  have dz' : NeighborPair B z w u := ⟨dz.1.symm,fun x e => (dz.2 x e).symm⟩
  have dw' : NeighborPair B w v z := ⟨dw.1.symm,fun x e => (dw.2 x e).symm⟩
  have bColor := left_arm_color sat el bm (sym wv) (sym zw) (sym uz) (sym uv) lw lz lb ab.symm
    bv bu du ba other arm capV capU dw' dz'
  have ua : B u a := arm_forced_direct sat (by omega) bm arm (fun h => G.partite uv.1 (h.trans aColor))
  have vb : B v b := arm_forced_direct sat (by omega) bm other (fun h => G.partite uv.1 (bColor.symm.trans h.symm))
  have highlow : ∀ {x y}, ¬LowAt B x → LowAt B y → x≠y :=
    fun h j k => h (k.symm ▸ j)
  have ea : a=c := by
    rcases capU a ua with e|e|e
    · exact False.elim (av e)
    · exact False.elim (highlow la lz e)
    · exact e
  have eb : b=d := by
    rcases capV b vb with e|e|e
    · exact False.elim (bu e)
    · exact False.elim (highlow lb lw e)
    · exact e
  have zz : z≠w := fun h => G.partite zw.1 (congrArg Prod.fst h)
  have nd : ([a,b,u,z,w,v] : List (CoreV k n)).Nodup := by
    simp [ab,au,av,bu,bv,uvne,zz,highlow la lz,highlow la lw,highlow lb lz,highlow lb lw,
      highlow hu lz,highlow hu lw,(highlow hv lz).symm,(highlow hv lw).symm]
  apply bad_serial_six_vertices sat el bm nd (sym ua) uz zw wv vb uv dz dw _ aColor
  intro i j edgeij im jm
  simp at im
  rcases im with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rcases capU j edgeij with h|h|h
    · exact False.elim (jm (by simp [h]))
    · exact False.elim (jm (by simp [h]))
    · exact False.elim (jm (by simp [h,←ea]))
  · rcases dz.2 j edgeij with h|h <;> exact False.elim (jm (by simp [h]))
  · rcases dw.2 j edgeij with h|h <;> exact False.elim (jm (by simp [h]))
  · rcases capV j edgeij with h|h|h
    · exact False.elim (jm (by simp [h]))
    · exact False.elim (jm (by simp [h]))
    · exact False.elim (jm (by simp [h,←eb]))

#print axioms exclude_actual_bad_ports
end LowerPath
end LongCyclePartite