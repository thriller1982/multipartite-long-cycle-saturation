import LowerResidueTwoCross

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton
variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

theorem no_defect_two_with_long (Q : Skeleton G A vs es) {s t : Nat}
    (sat : saturated G (4*s+2)) (hs : 4≤s) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (ex : ExactEdges G es) (noBad : Q.OnlyBadExcluded)
    (balance : (highListOf G A vs).length+t=2*s+2)
    (sum : ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=t)
    (cap : t≤4)
    (delta : 2*t=(doubleEdges G A es).length+2)
    (someD : 2≤(doubleEdges G A es).length)
    (assign : CoreV k n×CoreV k n → CoreV k n)
    (into : ∀ e∈doubleEdges G A es, assign e∈highListOf G A vs)
    (profile : (doubleEdges G A es).length=6 → ∀ x∈highListOf G A vs,
      (countCharges (doubleEdges G A es) assign x=0 ∧ Q.jointDegree x=3) ∨
      (countCharges (doubleEdges G A es) assign x=3 ∧
        degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=3)) : False := by
  classical
  let X := highListOf G A vs
  let D := doubleEdges G A es
  let g := fun x => Q.jointDegree x-3
  change (X.map g).sum=t at sum
  change X.length+t=2*s+2 at balance
  change 2*t=D.length+2 at delta
  change 2≤D.length at someD
  have nd : X.Nodup := (inside_nd vn A).filter _
  have min : ∀ x∈X,3≤Q.jointDegree x := by
    intro x xm
    have three := Skeleton.high_min_three bm vn size ex x xm
    have q := Q.degreeAdd x xm
    change degreeAt (edgeInsideList es A) x=Q.jointDegree x at q
    omega
  have minS := Q.simple_min_two sat (by omega) bm vn size five
  have complete : ∀ x∈X, ∀ y∈X,x.1≠y.1 → G.adj x y := by
    apply cross_complete_if_budget_strict sat bm vn all ex
    change 2*X.length+D.length≤4*s+2
    omega
  have non : D≠[] := by intro h; rw [h] at someD; simp at someD
  obtain ⟨e,em⟩ : ∃ e,e∈D := by
    cases h : D with
    | nil => exact False.elim (non h)
    | cons a t => exact ⟨a,by simp [h]⟩
  obtain ⟨a,am,b,bm0,diff,ap,bp,ae,be⟩ := Q.actual_double_old_pair all em
  obtain ⟨α,αm,cubic⟩ := Q.exists_cubic_old_of_excess min (by change (X.map g).sum<X.length; rw [sum]; omega)
  have other : ∃ y∈X,y.1≠α.1 := by
    by_cases h : a.1=α.1
    · exact ⟨b,bm0,fun hb => diff (h.trans hb.symm)⟩
    · exact ⟨a,am,h⟩
  obtain ⟨J,K,jdef,kdef,k1,k3,parts,kdegree,kcost⟩ :=
    Q.cross_color_partition vn complete αm cubic other
  change J.length+K.length=X.length at parts
  change K.length*(J.length-3)≤(X.map g).sum at kcost
  rw [sum] at kcost
  have getK {x : CoreV k n} (m : x∈X) (diff : x.1≠α.1) : x∈K := by
    rw [kdef]
    exact List.mem_filter.mpr ⟨m,by simp [diff]⟩
  have getX {x : CoreV k n} (m : x∈K) : x∈X := by
    rw [kdef] at m
    exact (List.mem_filter.mp m).1
  have max3 {x : CoreV k n} (x3 : Q.jointDegree x=3) (p : 1≤degreeAt Q.extraEdges x) (xm : x∈X) :
      degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=1 := by
    have mn := minS x xm
    unfold jointDegree at x3
    omega
  have rigid {x : CoreV k n} (xm : x∈X) (six : D.length=6) :
      degreeAt Q.simpleEdges x≤3 ∧ Q.jointDegree x≤5 := by
    rcases profile six x xm with h|h
    · have t := h.2
      unfold jointDegree at t
      omega
    · have t1 := h.2.1
      have t2 := h.2.2
      unfold jointDegree
      omega
  by_cases enough : 8≤X.length
  · have kc : K.length*(X.length-K.length-3)≤t := by
      have eq : X.length-K.length=J.length := by omega
      rwa [eq]
    obtain ⟨x8,t4,j1⟩ := ResidueTwo.separate_classes enough cap ⟨k1,k3⟩ kc
    have six : D.length=6 := by omega
    obtain ⟨x,xm⟩ : ∃ x,x∈K := by cases l : K with
      | nil => rw [l] at k1; simp at k1
      | cons x t => exact ⟨x,by simp [l]⟩
    have p := kdegree x xm
    have r := (rigid (getX xm) six).1
    omega
  · have atLeast : 6≤X.length := by omega
    have isN : X.length=6 ∨ X.length=7 := by omega
    rcases isN with n6|n7
    · have six : D.length=6 := by omega
      have ee : ∃ z∈X, countCharges D assign z≠0 := by
        apply Classical.byContradiction
        intro nope
        have m : ∀ z∈X,countCharges D assign z=0 := fun z zm =>
          Classical.byContradiction (fun ne => nope ⟨z,zm,ne⟩)
        have c := List.map_congr_left (l:=X) m
        have pay := charges_sum nd into
        change (X.map (countCharges D assign)).sum=D.length at pay
        rw [c,sum_const_roster,Nat.zero_mul] at pay
        omega
      obtain ⟨z,zm,dz⟩ := ee
      have z2 := ((profile six z zm).resolve_left (fun h => dz h.1)).2.1
      let C := X.filter (fun x => !(x.1==z.1))
      let P := X.filter (fun x => x.1==z.1)
      have zx : C.length≤2 := by
        have h := Q.cross_same_bound vn complete z.1 zm rfl
        change C.length≤degreeAt Q.simpleEdges z at h
        omega
      have cP := sum_partition_roster X (fun _ => 1) (fun x => x.1==z.1)
      change (P.map (fun _ => 1)).sum+(C.map (fun _ => 1)).sum=(X.map (fun _ => 1)).sum at cP
      simp only [sum_const_roster,Nat.one_mul] at cP
      have getZ : ∃ y∈X,y.1≠z.1 := by
        by_cases h : a.1=z.1
        · exact ⟨b,bm0,fun hb => diff (h.trans hb.symm)⟩
        · exact ⟨a,am,h⟩
      obtain ⟨y,ym,yy⟩ := getZ
      have my := (mem_high_list.mp ym).2
      have e : P.length≤degreeAt Q.simpleEdges y := by
        apply Q.cross_direct_simple_degree (nd.filter _) my.2 my.1
        intro u um
        obtain ⟨ux,hc⟩ := List.mem_filter.mp um
        have cc : u.1=z.1 := beq_iff_eq.mp hc
        have x := (mem_high_list.mp ux).2
        exact ⟨x.1,x.2,complete y ym u ux (fun eq => yy (eq.trans cc))⟩
      have y3 := (rigid ym six).1
      omega
    · have t3 : t=3 := by omega
      have js : K.length=1 ∨ K.length=3 := by
        by_cases k2 : K.length=2
        · have j5 : J.length=5 := by omega
          rw [k2,j5] at kcost
          omega
        · omega
      rcases js with j1|j3
      · obtain ⟨y,ym⟩ : ∃ y,y∈K := by cases l : K with
          | nil => rw [l] at k1; simp at k1
          | cons y t => exact ⟨y,by simp [l]⟩
        have yd := kdegree y ym
        have ye : 3≤g y := by unfold g jointDegree; omega
        have ylo : ∀ z∈X, 1≤degreeAt Q.extraEdges z → Q.jointDegree z=3 := by
          intro z zm zp
          by_cases e : y=z
          · subst z
            have h := sum_single_cost nd g (getX ym)
            have dl : 7≤Q.jointDegree y := by unfold jointDegree; omega
            change Q.jointDegree y-3≤(X.map g).sum at h
            rw [sum] at h
            omega
          · have h := sum_two_cost nd g (getX ym) zm e
            have m := min z zm
            change g y+g z≤(X.map g).sum at h
            rw [sum] at h
            have z0 : g z=0 := by omega
            change Q.jointDegree z-3=0 at z0
            omega
        have a0 := max3 (ylo a am ap) ap am
        have b0 := max3 (ylo b bm0 bp) bp bm0
        exact noBad e.1 e.2 em (by simpa [←ae,←be] using
          (And.intro a0.1 (And.intro a0.2 (And.intro b0.1 b0.2))))
      · obtain ⟨y,ym,yp⟩ : ∃ y∈K,1≤degreeAt Q.extraEdges y := by
          by_cases h : a.1=α.1
          · exact ⟨b,getK bm0 (fun hb => diff (h.trans hb.symm)),bp⟩
          · exact ⟨a,getK am h,ap⟩
        let f := fun x : CoreV k n => !(x.1==α.1)
        have hf : ∀ z∈X, highBit f z+hit z y≤g z := by
          intro z zm
          by_cases yz : z=y
          · subst z
            have a := kdegree y ym
            have lo : 2≤g y := by unfold g jointDegree; omega
            have hb : highBit f y≤1 := by unfold highBit; split <;> omega
            have hhit : hit y y=1 := by simp [hit]
            omega
          · have hhit : hit z y=0 := by simp [hit,yz]
            rw [hhit,Nat.add_zero]
            unfold highBit
            by_cases fc : f z=true
            · have zk : z∈K := by rw [kdef]; exact List.mem_filter.mpr ⟨zm,fc⟩
              have zz := kdegree z zk
              have lo : 1≤g z := by unfold g jointDegree; omega
              simpa [fc] using lo
            · simp [fc]
        have budget := sum_forced_plus_hit nd g f (getX ym) hf
        rw [←kdef,sum] at budget
        omega

#print axioms no_defect_two_with_long
end Skeleton
end LowerPath
end LongCyclePartite
