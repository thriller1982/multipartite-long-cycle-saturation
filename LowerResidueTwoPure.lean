import LowerResidueTwoMono

namespace LongCyclePartite
namespace LowerPath
theorem residue_cubic_same_parity_neighbors {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 16≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    (even : ∃ t,ell=2*t)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (h : CoreV k n → Bool)
    (alt : ∀ {a b}, Induced G.adj A a b → Alternates (Induced G.adj A) h a b)
    {u v x : CoreV k n} (xu : Induced G.adj A x u) (xv : Induced G.adj A x v)
    (flags : h u=h v)
    (cubic : degreeAt (edgeInsideList es A) x=3) :
    u.1=v.1 := by
  let B := Induced G.adj A
  apply Classical.byContradiction
  intro diff
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have ir : ∀ {a b}, B a b → a≠b := fun e n => G.partite e.1 (congrArg Prod.fst n)
  have no : ¬G.adj u v := fun e =>
    (alt ⟨e,xu.2.2,xv.2.2⟩).2 flags
  obtain ⟨p,pn,pc,ph,pt,pl⟩ := maximal_robust_captures G.symmetric bm xu.2.2 xv.2.2
    (paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff no))
  have cp := chain_mono @alt p pc
  have odd := alternating_odd_count h p cp ph pt flags
  obtain ⟨evenHalf,hEll⟩ := even
  have room : ell+1≤p.length := by omega
  by_cases occ : x∈p
  · let E := edgeInsideList es A
    let N := neighborsIn E x
    have en : E.Nodup := edge_inside_nd exactE.1 A
    have orE : ∀ a b, (a,b)∈E → (b,a)∉E :=
      fun a b ha hb => exactE.2.1 _ _ (edge_inside_mem.mp ha).1 (edge_inside_mem.mp hb).1
    have nn : N.Nodup := neighborsIn_nodup en orE x
    have nr : ∀ e∈E,e.1≠e.2 := by
      rintro ⟨a,b⟩ m
      exact ir ((induced_edges_complete exactE A _ _).mpr (Or.inl m))
    have count : N.length=3 := (degree_eq_neighborsIn nr x).symm.trans cubic
    obtain ⟨z,zm,notOld⟩ := exists_outside_roster (r:=[u,v]) nn (by rw [count]; simp)
    have zu : z≠u := fun h => notOld (by simp [h])
    have zv : z≠v := fun h => notOld (by simp [h])
    have uv : u≠v := fun h => diff (congrArg Prod.fst h)
    have xz := (induced_edges_complete exactE A _ _).mpr (mem_neighborsIn.mp zm)
    have n3 : ([u,v,z] : List (CoreV k n)).Nodup := by simp [uv,zu.symm,zv.symm]
    have support : ∀ y∈([u,v,z] : List (CoreV k n)), B x y := by
      intro y ym
      simp at ym
      rcases ym with rfl|rfl|rfl
      · exact xu
      · exact xv
      · exact xz
    have cap : ∀ y, B x y → y=u ∨ y=v ∨ y=z := by
      simpa using degree_roster_exhaust en orE nr (induced_edges_complete exactE A)
        n3 support cubic
    obtain ⟨cyc,a,b,nd,c,f,l,cl,lg,sz⟩ := shared_cubic_end_forbids_path @sym (by omega)
      xu xv cap pn pc ph pt occ (ir xu) (ir xv) room
    exact sat.1 ⟨cyc,a,b,nd,chain_mono (fun e => e.1) _ c,f,l,cl.1,lg,sz⟩
  · have nd := Alternating.nodup_add_last p x occ pn
    have c := chain_append_one pc pt (sym xv)
    have f : (p++[x]).head?=some u := by
      cases p with
      | nil => cases ph
      | cons a r => exact ph
    have l : (p++[x]).getLast?=some x := by rw [List.getLast?_append]; rfl
    exact sat.1 ⟨p++[x],u,x,nd,chain_mono (fun e => e.1) _ c,f,l,xu.1,
      by simp; omega,by simp; omega⟩

private theorem residue_color_alternating_low_walk {V W : Type} {R : V → V → Prop}
    (flag : V → Bool) (color : V → W)
    (pair : ∀ {a b c}, R a b → R b c → flag a=false → flag c=false → color a=color c)
    (p : List V) {a b : V} (c : chain (Alternates R flag) p)
    (f : p.head?=some a) (l : p.getLast?=some b) (la : flag a=false) (lb : flag b=false) :
    color a=color b := by
  cases p with
  | nil => cases f
  | cons a₀ t =>
    have ae : a₀=a := Option.some.inj f
    subst a₀
    cases t with
    | nil => exact congrArg color (Option.some.inj l)
    | cons x q =>
      have xh : flag x=true := by
        cases e : flag x
        · exact False.elim (c.1.2 (la.trans e.symm))
        · rfl
      cases q with
      | nil =>
        have e : x=b := Option.some.inj l
        exact False.elim (Bool.noConfusion (xh.symm.trans (e.symm ▸ lb)))
      | cons y q =>
        have yl : flag y=false := by
          cases e : flag y
          · rfl
          · exact False.elim (c.2.1.2 (xh.trans e.symm))
        have last : (y::q).getLast?=some b := by simpa using l
        exact (pair c.1.1 c.2.1.1 la yl).trans
          (residue_color_alternating_low_walk flag color @pair (y::q) c.2.2 rfl last yl lb)
termination_by p.length


namespace Skeleton

theorem residue_pure_impossible {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (even : ∃ q,ell=2*q)
    (hk : 3≤k) (hn : 0<n) (bm : MaximalRobust G.adj A) (has : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (rank : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length)
    (big : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (low : ∃ y,y∈lowList G A vs)
    (sum : ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum≤1)
    (mono : ∀ {a b}, a∈highListOf G A vs → b∈highListOf G A vs → a.1=b.1)
    (alt : ∀ {a b}, Induced G.adj A a b → Alternates (Induced G.adj A) (coreHigh G A) a b) :
    False := by
  let X := highListOf G A vs
  let B := Induced G.adj A
  let f := coreHigh G A
  let cost := fun x => Q.jointDegree x-3
  have bySum : (X.map cost).sum≤1 := sum
  have nd : X.Nodup := (inside_nd vn A).filter _
  have min {x} (xm : x∈X) : 3≤Q.jointDegree x := by
    have h : degreeAt (edgeInsideList es A) x=Q.jointDegree x := Q.degreeAdd x xm
    rw [←h]
    exact high_min_three bm vn big ex x xm
  have deletable : ∃ d∈X,∀ x∈X,x≠d → Q.jointDegree x=3 := by
    by_cases bad : ∃ d∈X,Q.jointDegree d≠3
    · obtain ⟨d,dm,neq⟩ := bad
      refine ⟨d,dm,?_⟩
      intro x xm xd
      have le := sum_two_cost nd cost xm dm xd
      change Q.jointDegree x-3+(Q.jointDegree d-3)≤_ at le
      have md := min dm
      have mx := min xm
      omega
    · obtain ⟨d,dm,_⟩ := exists_outside_roster (r:=[]) nd
        (by change 0 < (highListOf G A vs).length; omega)
      exact ⟨d,dm,fun x xm _ => Classical.byContradiction (fun h => bad ⟨x,xm,h⟩)⟩
  obtain ⟨d,dm,dc⟩ := deletable
  have dh : ¬LowAt B d := (mem_high_list.mp dm).2.2
  obtain ⟨z,zm⟩ := low
  have zl := (mem_low_list.mp zm).2
  have mid_mono {y} (ya : A y) (yl : LowAt B y) : y.1=z.1 := by
    let R := Induced G.adj (fun a => A a ∧ a≠d)
    have yd : y≠d := fun e => dh (e ▸ yl)
    have zd : z≠d := fun e => dh (e ▸ zl.2)
    obtain ⟨p,c,ph,pt,allp⟩ := bm.1 d y z ya zl.1 yd zd
    have cin : chain R p := chain_induced p c allp
    have astr : ∀ {a b}, R a b → Alternates R f a b :=
      fun ab => ⟨ab,(alt ⟨ab.1,ab.2.1.1,ab.2.2.1⟩).2⟩
    apply residue_color_alternating_low_walk f Prod.fst _ p (chain_mono @astr p cin) ph pt
      ((coreLow_iff ya).mpr yl) ((coreLow_iff zl.1).mpr zl.2)
    intro a b c ab bc af cf
    have ae : B b a := ⟨G.symmetric ab.1,ab.2.2.1,ab.2.1.1⟩
    have ce : B b c := ⟨bc.1,bc.2.1.1,bc.2.2.1⟩
    have bb : f b=true := by
      cases t : f b
      · exact False.elim ((alt ae).2 (t.trans af.symm))
      · rfl
    have be : b∈X := mem_high_list.mpr ⟨all b,ae.2.1,(coreHigh_iff.mp bb).2⟩
    have deg := (Q.degreeAdd b be).trans (dc b be ab.2.2.2)
    exact residue_cubic_same_parity_neighbors sat (by omega) bm even ex f @alt ae ce (af.trans cf.symm) deg
  refine two_color_exact_rank_impossible sat el hk hn bm has vn all ex rank (c:=d.1) (d:=z.1) ?_ even
  intro y ya
  by_cases yl : LowAt B y
  · exact Or.inr (mid_mono ya yl)
  · exact Or.inl (mono (mem_high_list.mpr ⟨all y,ya,yl⟩) dm)

theorem residue_zero_defect_one_impossible {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (hk : 3≤k) (hn : 0<n)
    (bm : MaximalRobust G.adj A) (has : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    (th : ell=2*(highListOf G A vs).length)
    (rank : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length)
    (big : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (low : ∃ y,y∈lowList G A vs)
    (sum : ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=1) : False := by
  have nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v →
      Induced G.adj A u v → LowAt (Induced G.adj A) z →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False :=
    fun a b c d e f => Q.residue_defect_one_no_mixed sat el bm vn all ex empty th big five sum a b c d e f
  have mono {a b} (am : a∈highListOf G A vs) (bm' : b∈highListOf G A vs) : a.1=b.1 :=
    tight_no_mixed_old_mono sat (by omega) bm vn all ex empty th big five low @nomix am bm'
  exact Q.residue_pure_impossible sat el ⟨_,th⟩ hk hn bm has vn all ex rank big five low
    (by rw [sum]; exact Nat.le_refl _) @mono (fun e => old_mono_gives_alternates all ex empty @mono e)

end Skeleton

#print axioms residue_cubic_same_parity_neighbors
#print axioms Skeleton.residue_pure_impossible
#print axioms Skeleton.residue_zero_defect_one_impossible
end LowerPath
end LongCyclePartite




