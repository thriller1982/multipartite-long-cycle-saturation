import LowerResidueTwoSingleLongEnd

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton

theorem defect_one_four_degree_others_cubic {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (bm : MaximalRobust G.adj A) (vn : vs.Nodup) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length)
    (sum : ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=1)
    {d : CoreV k n} (dm : d∈highListOf G A vs) (d4 : Q.jointDegree d=4) :
    ∀ {v}, v∈highListOf G A vs → v≠d → Q.jointDegree v=3 := by
  let X := highListOf G A vs
  let cost := fun w => Q.jointDegree w-3
  have nd : X.Nodup := (inside_nd vn A).filter _
  have ss : (X.map cost).sum=1 := sum
  intro v vm vd
  have w := sum_two_cost nd cost vm dm vd
  change Q.jointDegree v-3+(Q.jointDegree d-3)≤_ at w
  have deg : degreeAt (edgeInsideList es A) v=Q.jointDegree v := Q.degreeAdd v vm
  have min := deg ▸ high_min_three bm vn big ex v vm
  omega

theorem old_roster_mono_of_cross_complete {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    {L : List (CoreV k n)} (nd : L.Nodup) (big : 8≤L.length)
    (old : ∀ x∈L,x∈highListOf G A vs)
    (cross : ∀ x∈L,∀ y∈L,x.1≠y.1 → G.adj x y)
    (cap : ∀ x∈L,Q.jointDegree x≤4)
    {a : CoreV k n} (am : a∈L) (ad : Q.jointDegree a=3) :
    ∀ x∈L,x.1=a.1 := by
  intro x xm
  apply Classical.byContradiction
  intro diff
  let f := fun v : CoreV k n => v.1==a.1
  let J := L.filter f
  let K := L.filter (fun v => !f v)
  have Jpart {z} (m : z∈J) : z∈L ∧ z.1=a.1 :=
    ⟨(List.mem_filter.mp m).1,beq_iff_eq.mp (List.mem_filter.mp m).2⟩
  have Kpart {z} (m : z∈K) : z∈L ∧ z.1≠a.1 := by
    obtain ⟨e,h⟩ := List.mem_filter.mp m
    exact ⟨e,fun eq => by simp [f,eq] at h⟩
  have aH := (mem_high_list.mp (old a am)).2
  have kdeg : K.length≤degreeAt Q.simpleEdges a := by
    apply Q.cross_direct_simple_degree (nd.filter _) aH.2 aH.1
    intro v vm
    obtain ⟨vl,ne⟩ := Kpart vm
    have vh := (mem_high_list.mp (old v vl)).2
    exact ⟨vh.1,vh.2,cross a am v vl (fun e => ne e.symm)⟩
  have xH := (mem_high_list.mp (old x xm)).2
  have jdeg : J.length≤degreeAt Q.simpleEdges x := by
    apply Q.cross_direct_simple_degree (nd.filter _) xH.2 xH.1
    intro v vm
    obtain ⟨vl,co⟩ := Jpart vm
    have vh := (mem_high_list.mp (old v vl)).2
    exact ⟨vh.1,vh.2,cross x xm v vl (fun e => diff (e.trans co))⟩
  have xe := cap x xm
  unfold jointDegree at ad xe
  have h := sum_partition_roster L (fun _ => 1) f
  change (J.map (fun _ => 1)).sum+(K.map (fun _ => 1)).sum=(L.map (fun _ => 1)).sum at h
  simp only [sum_const_roster,Nat.one_mul] at h
  omega

theorem single_long_cubic_direct_impossible {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (hk : 3≤k) (hn : 0<n)
    (bm : MaximalRobust G.adj A) (has : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (th : ell=2*(highListOf G A vs).length)
    (rank : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length)
    (sum : ((highListOf G A vs).map (fun x=>Q.jointDegree x-3)).sum=1)
    {v q r u b : CoreV k n}
    (vq : Induced G.adj A v q) (qr : Induced G.adj A q r)
    (ru : Induced G.adj A r u) (vu : Induced G.adj A v u)
    (ql : LowAt (Induced G.adj A) q) (rl : LowAt (Induced G.adj A) r)
    (vh : coreHigh G A v=true) (uh : coreHigh G A u=true) (bh : coreHigh G A b=true)
    (qp : NeighborPair (Induced G.adj A) q v r) (rp : NeighborPair (Induced G.adj A) r q u)
    (one : doubleEdges G A es=[(q,r)] ∨ doubleEdges G A es=[(r,q)])
    (u4 : Q.jointDegree u=4)
    (cap : ∀ t,Induced G.adj A v t → t=u ∨ t=q ∨ t=b) : False := by
  let X := highListOf G A vs
  let L := X.erase v
  have nd : X.Nodup := (inside_nd vn A).filter _
  have vm : v∈X := mem_high_list.mpr ⟨all _,vq.2.1,(coreHigh_iff.mp vh).2⟩
  have um : u∈X := mem_high_list.mpr ⟨all _,ru.2.2,(coreHigh_iff.mp uh).2⟩
  have uv : u≠v := fun e => G.partite vu.1 (congrArg Prod.fst e.symm)
  have uL : u∈L := (List.mem_erase_of_ne uv).mpr um
  have len : 9≤X.length := by change ell=2*X.length at th; omega
  have l8 : 8≤L.length := by change 8≤(X.erase v).length; rw [List.length_erase_of_mem vm]; omega
  have oneN : (doubleEdges G A es).length=1 := by rcases one with h|h <;> simp [h]
  have c0 := cubic_direct_exit_forces_cross_complete sat el bm vn all ex big th oneN vm uh bh cap
  have old {x} (xm : x∈L) : x∈X := List.mem_of_mem_erase xm
  have off {x} (xm : x∈L) : x≠v := fun e => (List.Nodup.not_mem_erase nd) (e ▸ xm)
  have comp : ∀ x∈L,∀ y∈L,x.1≠y.1 → G.adj x y :=
    fun x xm y ym d => c0 x (old xm) y (old ym) (off xm) (off ym) d
  have cub {x} (xm : x∈X) (xu : x≠u) : Q.jointDegree x=3 :=
    Q.defect_one_four_degree_others_cubic bm vn ex big sum um u4 xm xu
  have upper : ∀ x∈L,Q.jointDegree x≤4 := by
    intro x xm
    by_cases h : x=u
    · subst x; simp only [u4,Nat.le_refl]
    · rw [cub (old xm) h]
      decide
  obtain ⟨w,wm,wn⟩ := exists_outside_roster (r:=[v,u]) nd (by change 2<X.length; omega)
  have wv : w≠v := fun e => wn (by simp [e])
  have wu : w≠u := fun e => wn (by simp [e])
  have mono := Q.old_roster_mono_of_cross_complete (nd.erase _) l8 (fun _ m => old m) comp upper
    ((List.mem_erase_of_ne wv).mpr wm) (cub wm wu)
  have rest (x : CoreV k n) (xf : coreHigh G A x=true) (xv : x≠v) : x.1=u.1 := by
    have xO := (coreHigh_iff.mp xf)
    exact (mono x ((List.mem_erase_of_ne xv).mpr (mem_high_list.mpr ⟨all _,xO.1,xO.2⟩))).trans (mono u uL).symm
  have only (t) (vt : Induced G.adj A v t) (tl : LowAt (Induced G.adj A) t) : t=q := by
    rcases cap t vt with rfl|rfl|rfl
    · exact False.elim ((coreHigh_iff.mp uh).2 tl)
    · rfl
    · exact False.elim ((coreHigh_iff.mp bh).2 tl)
  have cubActual (x : CoreV k n) (xf : coreHigh G A x=true) (xu : x≠u) :
      degreeAt (edgeInsideList es A) x=3 := by
    have xO := (coreHigh_iff.mp xf)
    have xm := mem_high_list.mpr ⟨all _,xO.1,xO.2⟩
    exact (Q.degreeAdd x xm).trans (cub xm xu)
  exact residue_singleton_old_finishes sat el ⟨_,th⟩ hk hn bm has vn all ex rank uh cubActual
    vq qr ru vu ql rl vh uh qp rp one rest only

#print axioms defect_one_four_degree_others_cubic
#print axioms old_roster_mono_of_cross_complete
#print axioms single_long_cubic_direct_impossible
end Skeleton
end LowerPath
end LongCyclePartite


