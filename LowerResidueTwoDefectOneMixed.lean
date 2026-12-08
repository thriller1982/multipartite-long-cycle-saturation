import LowerResidueTwoUniqueMixed

namespace LongCyclePartite
namespace LowerPath

theorem cubic_parallel_mixed_mid_unique {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    {w u a b x : CoreV k n} (wu : Induced G.adj A w u)
    (wa : Induced G.adj A w a) (wb : Induced G.adj A w b)
    (au : Induced G.adj A a u) (bu : Induced G.adj A b u)
    (al : LowAt (Induced G.adj A) a) (bl : LowAt (Induced G.adj A) b)
    (ud : degreeAt (edgeInsideList es A) u≤3)
    (xh : coreHigh G A x=true) (xw : x≠w) (xu : x≠u) : a=b := by
  let B := Induced G.adj A
  let f := coreHigh G A
  apply Classical.byContradiction
  intro ab
  have wu' : w≠u := fun e => G.partite wu.1 (congrArg Prod.fst e)
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have ap := pair_of_low_ends al (sym wa) au wu'
  have bp := pair_of_low_ends bl (sym wb) bu wu'
  have wn : w≠a := fun e => G.partite wa.1 (congrArg Prod.fst e)
  have wn' : w≠b := fun e => G.partite wb.1 (congrArg Prod.fst e)
  have uc := block_neighbors_roster (A:=A) ex (L:=[w,a,b]) (by simp [wn,wn',ab]) (x:=u)
    (by intro t m; simp at m; rcases m with rfl|rfl|rfl <;> first | exact sym wu | exact sym au | exact sym bu)
    (by simpa using ud)
  have xa : x≠a := fun e => Bool.noConfusion (xh.symm.trans (e.symm ▸ (coreLow_iff wa.2.2).mpr al))
  have xb : x≠b := fun e => Bool.noConfusion (xh.symm.trans (e.symm ▸ (coreLow_iff wb.2.2).mpr bl))
  apply robust_closed_after_delete (S:=fun t => t=u ∨ t=a ∨ t=b) bm.1 wu.2.2 (coreHigh_iff.mp xh).1
    wu'.symm xw (Or.inl rfl) (fun h => h.elim xu (fun h => h.elim xa xb))
  intro i j ii ij jw
  rcases ii with rfl|rfl|rfl
  · exact (by simpa using uc j ij : j=w ∨ j=a ∨ j=b).resolve_left jw |>.elim
      (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
  · exact Or.inl ((ap.2 j ij).resolve_left jw)
  · exact Or.inl ((bp.2 j ij).resolve_left jw)

namespace Skeleton

theorem residue_defect_one_no_mixed {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    (th : ell=2*(highListOf G A vs).length) (big : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length)
    (sum : ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=1) :
    ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v → Induced G.adj A u v →
      LowAt (Induced G.adj A) z → ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False := by
  let X := highListOf G A vs
  let B := Induced G.adj A
  let g := fun x => Q.jointDegree x-3
  have snd : (X.map g).sum=1 := sum
  have nd : X.Nodup := (inside_nd vn A).filter _
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have geom {x} (xm : x∈X) : degreeAt (edgeInsideList es A) x=Q.jointDegree x := Q.degreeAdd x xm
  have min {x} (xm : x∈X) : 3≤Q.jointDegree x := by
    rw [←geom xm]
    exact high_min_three bm vn big ex x xm
  have cap {x} (xm : x∈X) : Q.jointDegree x≤4 := by
    have le := sum_single_cost nd g xm
    change Q.jointDegree x-3≤_ at le
    omega
  have outside {w x} (wm : w∈X) (xm : x∈X) (w4 : Q.jointDegree w=4) (ne : w≠x) :
      Q.jointDegree x=3 := by
    have le := sum_two_cost nd g wm xm ne
    change Q.jointDegree w-3+(Q.jointDegree x-3)≤_ at le
    have mn := min xm
    omega
  have has4 {x z y} (xz : B x z) (zy : B z y) (xy : B x y) (lo : LowAt B z)
      (xh : ¬LowAt B x) (yh : ¬LowAt B y) :
      Q.jointDegree x=4 ∨ Q.jointDegree y=4 := by
    have xm : x∈X := mem_high_list.mpr ⟨all _,xz.2.1,xh⟩
    have ym : y∈X := mem_high_list.mpr ⟨all _,zy.2.2,yh⟩
    by_cases x4 : Q.jointDegree x=4
    · exact Or.inl x4
    by_cases y4 : Q.jointDegree y=4
    · exact Or.inr y4
    have low : ∃ t,t∈lowList G A vs := ⟨z,mem_low_list.mpr ⟨all z,xz.2.2,lo⟩⟩
    have d3 (q : CoreV k n) (m : q∈X) (no : Q.jointDegree q≠4) : Q.jointDegree q=3 := by
      have a := cap m
      have b := min m
      omega
    exact False.elim (residue_tight_mixed_has_noncubic_endpoint sat el bm vn all big five low ex Q
      empty th xz zy xy lo xh yh (d3 x xm x4) (d3 y ym y4))
  have unique_center {w x} (wm : w∈X) (xm : x∈X) (w4 : Q.jointDegree w=4)
      (x4 : Q.jointDegree x=4) : x=w := by
    apply Classical.byContradiction
    intro ne
    have t := outside wm xm w4 (fun h => ne h.symm)
    omega
  have kill {w u z} (wu : B w u) (wz : B w z) (zu : B z u) (lo : LowAt B z)
      (wh : ¬LowAt B w) (uh : ¬LowAt B u) (w4 : Q.jointDegree w=4) : False := by
    have wm : w∈X := mem_high_list.mpr ⟨all _,wu.2.1,wh⟩
    have um : u∈X := mem_high_list.mpr ⟨all _,wu.2.2,uh⟩
    have wne : w≠u := fun e => G.partite wu.1 (congrArg Prod.fst e)
    have ud : degreeAt (edgeInsideList es A) u≤3 := by simp only [geom um,outside wm um w4 wne,Nat.le_refl]
    have wd : degreeAt (edgeInsideList es A) w≤4 := by simp only [geom wm,w4,Nat.le_refl]
    have only_center {v b} (wv : B w v) (wb : B w b) (bv : B b v) (bl : LowAt B b)
        (vh : ¬LowAt B v) : b=z := by
      have vm : v∈X := mem_high_list.mpr ⟨all _,wv.2.2,vh⟩
      by_cases vu : v=u
      · subst v
        obtain ⟨r,rm,rn⟩ := exists_outside_roster (r:=[w,u]) nd
          (by change 2 < (highListOf G A vs).length; omega)
        exact (cubic_parallel_mixed_mid_unique bm ex wu wz wb zu bv lo bl ud
          (coreHigh_iff.mpr (mem_high_list.mp rm).2)
          (fun e => rn (by simp [e])) (fun e => rn (by simp [e]))).symm
      · have vd : degreeAt (edgeInsideList es A) v≤3 := by
          simp only [geom vm,outside wm vm w4 (fun e => G.partite wv.1 (congrArg Prod.fst e)),Nat.le_refl]
        apply Classical.byContradiction
        intro ne
        exact tight_two_mixed_ports_impossible sat bm vn all ex empty th (by omega)
          wm um vm wu wv wz wb zu bv lo bl (fun e => vu e.symm) (fun h => ne h.symm) wd ud vd
    apply tight_unique_mixed_impossible sat el bm vn all ex empty th big five wm um wu wz zu lo ud
    intro i m j im mj ij ml ih jh
    have xm : i∈X := mem_high_list.mpr ⟨all _,ij.2.1,ih⟩
    have ym : j∈X := mem_high_list.mpr ⟨all _,ij.2.2,jh⟩
    rcases has4 im mj ij ml ih jh with h|h
    · have eq := unique_center wm xm w4 h
      subst i
      exact only_center ij im mj ml jh
    · have eq := unique_center wm ym w4 h
      subst j
      exact only_center (sym ij) (sym mj) (sym im) ml ih
  intro u z v uz zv uv zl uh vh
  rcases has4 uz zv uv zl uh vh with h|h
  · exact kill uv uz zv zl uh vh h
  · exact kill (sym uv) (sym zv) (sym uz) zl vh uh h

#print axioms cubic_parallel_mixed_mid_unique
#print axioms residue_defect_one_no_mixed
end Skeleton
end LowerPath
end LongCyclePartite


