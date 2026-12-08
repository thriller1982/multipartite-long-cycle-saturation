import LowerResidueTwoPure

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton

theorem residue_two_final_two_cases {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es) {s : Nat}
    (sat : saturated G (4*s+2)) (hs : 4≤s) (hk : 3≤k) (hn : 0<n)
    (bm : MaximalRobust G.adj A) (has : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (low : ∃ y,y∈lowList G A vs) (budget : es.length=vs.length+s+1) :
    (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length ∧
    ((doubleEdges G A es=[] ∧ (highListOf G A vs).length=2*s+2 ∧
      (∀ x∈highListOf G A vs,Q.jointDegree x=3) ∧
      (∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v → Induced G.adj A u v →
        LowAt (Induced G.adj A) z → ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False) ∧
      ∃ x∈highListOf G A vs, ∃ y∈highListOf G A vs, x.1≠y.1 ∧ ¬G.adj x y) ∨
     ((doubleEdges G A es).length=1 ∧ (highListOf G A vs).length=2*s+1 ∧
      ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=1)) := by
  let X := highListOf G A vs
  let B := Induced G.adj A
  let cost := fun x => Q.jointDegree x-3
  have el : 18≤4*s+2 := by omega
  obtain ⟨t,rankN,raw,rank,case'⟩ := Q.residue_two_tight_reduction sat hs hk hn bm has vn all big five low ex budget
  refine ⟨rank,?_⟩
  rcases case' with ⟨zero,small⟩|⟨one,tone⟩
  · have empty : doubleEdges G A es=[] := by simpa using zero
    by_cases e : t=1
    · rw [e] at raw rankN
      have th : 4*s+2=2*X.length := by change X.length+1=2*s+2 at rankN; omega
      exact False.elim (Q.residue_zero_defect_one_impossible sat el hk hn bm has vn all ex empty th rank big five low raw)
    have tz : t=0 := by omega
    rw [tz] at raw rankN
    change X.length+0=2*s+2 at rankN
    have hN : X.length=2*s+2 := by omega
    have nd : X.Nodup := (inside_nd vn A).filter _
    have raw : (X.map cost).sum=0 := raw
    have cube : ∀ x∈X,Q.jointDegree x=3 := by
      intro x xm
      have deg : degreeAt (edgeInsideList es A) x=Q.jointDegree x := Q.degreeAdd x xm
      have min : 3≤Q.jointDegree x := deg ▸ high_min_three bm vn big ex x xm
      have upper := sum_single_cost nd cost xm
      change Q.jointDegree x-3≤_ at upper
      omega
    have nomix : ∀ {u z v}, B u z → B z v → B u v → LowAt B z → ¬LowAt B u → ¬LowAt B v → False :=
      fun a b c d e f => Q.residue_zero_cubic_mixed_impossible sat hs bm vn all big five ex empty hN cube a b c d e f
    refine Or.inl ⟨empty,hN,cube,@nomix,?_⟩
    apply Classical.byContradiction
    intro absent
    have complete : ∀ x∈X,∀ y∈X,x.1≠y.1 → G.adj x y := by
      intro x xm y ym diff
      apply Classical.byContradiction
      intro no
      exact absent ⟨x,xm,y,ym,diff,no⟩
    have mono {a b} (am : a∈X) (bm' : b∈X) : a.1=b.1 := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨J,K,j,k,kl,kr,count,_,le⟩ := Q.cross_color_partition vn complete am (cube a am)
        ⟨b,bm',fun e => diff e.symm⟩
      change J.length+K.length=X.length at count
      change K.length*(J.length-3)≤(X.map cost).sum at le
      have cap : J.length-3≤K.length*(J.length-3) := by
        simpa using Nat.mul_le_mul_right (J.length-3) kl
      omega
    exact Q.residue_pure_impossible sat el ⟨2*s+1,by omega⟩ hk hn bm has vn all ex rank big five low
      (by omega) @mono (fun e => old_mono_gives_alternates all ex empty @mono e)
  · rw [tone] at raw rankN
    have hN : (highListOf G A vs).length=2*s+1 := by omega
    exact Or.inr ⟨one,hN,raw⟩

#print axioms residue_two_final_two_cases
end Skeleton
end LowerPath
end LongCyclePartite




