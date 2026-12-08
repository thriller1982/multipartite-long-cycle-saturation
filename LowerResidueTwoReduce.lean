import LowerResidueTwoDefectOne

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton

variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

private theorem residue_rank_arithmetic {N t I H E V U W sum s : Nat}
    (h1 : N+t=2*s+2) (h2 : E=V+s+1)
    (h3 : I+V=H+E) (h4 : I+N=U+W+H)
    (h5 : sum+3*N=2*(U+W)) : sum=t := by omega

private theorem residue_defect_arithmetic {D t δ : Nat}
    (defect : 2*t=D+δ) (lo : δ≤2) (cap : D≤3*δ) (long : 2≤D) :
    (δ=2 ∧ t≤4) ∨ (δ=1 ∧ D=3 ∧ t=2) := by omega

private theorem residue_final_arithmetic {D t δ : Nat}
    (balance : 2*t=D+δ) (lo : δ≤2) (rest : D≤1) :
    (D=0 ∧ t≤1) ∨ (D=1 ∧ t=1) := by omega

theorem residue_two_tight_reduction (Q : Skeleton G A vs es) {s : Nat}
    (sat : saturated G (4*s+2)) (hs : 4≤s) (hk : 3≤k) (hn : 0<n)
    (bm : MaximalRobust G.adj A) (ht : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (size : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (low : ∃ x,x∈lowList G A vs)
    (ex : ExactEdges G es) (budget : es.length=vs.length+s+1) :
    ∃ t : Nat,
      (highListOf G A vs).length+t=2*s+2 ∧
      ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=t ∧
      (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length ∧
      (((doubleEdges G A es).length=0) ∧ t≤1 ∨
        (doubleEdges G A es).length=1 ∧ t=1) := by
  let X := highListOf G A vs
  let D := (doubleEdges G A es).length
  have el : 18≤4*s+2 := by omega
  obtain ⟨assign,into,touch,valid⟩ := Q.residue_allocate_actual sat el bm vn all size five ex
  obtain ⟨t,δ,ht1,ht2,small,pay,rr,tight⟩ :=
    residue_two_charge_bridge sat hk hn bm ht vn all size five low ex budget Q assign into valid
  change X.length+t=2*s+2 at ht1
  change 2*t=D+δ at ht2
  change D≤3*δ at pay
  have ac : (edgeInsideList es A).length+X.length =
      Q.simpleEdges.length+Q.extraEdges.length+(insideList vs A).length := by
    simpa [Skeleton.simpleEdges,Skeleton.extraEdges,X] using Q.countAdd
  have min : ∀ x∈X,3≤Q.jointDegree x := by
    intro x xm
    have three := Skeleton.high_min_three bm vn size ex x xm
    have q := Q.degreeAdd x xm
    change degreeAt (edgeInsideList es A) x=Q.jointDegree x at q
    omega
  have sum0 := Q.excess_sum_by_rank all vn min
  change (X.map (fun x => Q.jointDegree x-3)).sum+3*X.length =
     2*(Q.simpleEdges.length+Q.extraEdges.length) at sum0
  have sm : (X.map (fun x => Q.jointDegree x-3)).sum=t :=
    residue_rank_arithmetic ht1 budget rr ac sum0
  have last : D≤1 := by
    apply Classical.byContradiction
    intro gt
    have ge : 2≤D := by omega
    rcases residue_defect_arithmetic ht2 small pay ge with ⟨two,bound⟩|⟨one,d3,t2⟩
    · have gh : 2*t=D+2 := ht2.trans (congrArg (D+·) two)
      have no := exclude_actual_bad_ports sat (by omega) bm vn all size five ex Q
      have profile : (doubleEdges G A es).length=6 → ∀ x∈X,
          (countCharges (doubleEdges G A es) assign x=0 ∧ Q.jointDegree x=3) ∨
          (countCharges (doubleEdges G A es) assign x=3 ∧
            degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=3) := by
        intro six x xm
        have six' : 3*δ=6 := by rw [two]
        exact tight (six.trans six'.symm) x xm
      exact Q.no_defect_two_with_long sat hs bm vn all size five ex no ht1 sm bound gh ge assign into profile
    · have three' : 3*δ=3 := by rw [one]
      have all3 : D=3*δ := d3.trans three'.symm
      have profile : ∀ x∈X,
          (countCharges (doubleEdges G A es) assign x=0 ∧ Q.jointDegree x=3) ∨
          (countCharges (doubleEdges G A es) assign x=3 ∧
            degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=3) := by
        intro x xm
        exact tight all3 x xm
      have hN : X.length=2*s := Nat.add_right_cancel (t2 ▸ ht1)
      have sm2 := sm.trans t2
      exact Q.no_defect_one_three_long sat hs bm vn all size ex hN sm2 d3 assign into touch profile
  exact ⟨t,ht1,sm,rr,residue_final_arithmetic ht2 small last⟩

#print axioms residue_two_tight_reduction
end Skeleton
end LowerPath
end LongCyclePartite
