import LowerResidueTwoOnlyLong

namespace LongCyclePartite
namespace LowerPath
open FlowerBase.InsertPath (steps picked picked_iff)

theorem actual_route_weight_summary {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    (ex : ExactEdges G es) {vs : List (CoreV k n)} (all : ∀ x,x∈vs)
    {p : List (CoreV k n)} {a b : CoreV k n} (pn : p.Nodup)
    (pc : chain (Induced G.adj A) p) (ph : p.head?=some a) (pt : p.getLast?=some b) :
    p.length+highBit (coreHigh G A) a+highBit (coreHigh G A) b+countDirect (coreHigh G A) p ≤
      2*(p.filter (coreHigh G A)).length+1+(routeLabels (doubleTag (doubleEdges G A es)) p).length ∧
    (p.filter (coreHigh G A)).length≤(highListOf G A vs).length ∧
    (routeLabels (doubleTag (doubleEdges G A es)) p).length≤(doubleEdges G A es).length := by
  classical
  let X := highListOf G A vs
  let D := doubleEdges G A es
  let B := Induced G.adj A
  let f := coreHigh G A
  have loc : ∀ {i j}, B i j → 1≤highBit f i+highBit f j+labelBit (doubleTag D) i j := by
    intro i j e
    simpa [f,coreHigh,blockHigh,highBit,e.2.1,e.2.2,B,D] using doubleTag_cover_edge ex e
  have cover : ∀ z,f z=true → z∈X := fun z h =>
    mem_high_list.mpr ⟨all z,(coreHigh_iff.mp h).1,(coreHigh_iff.mp h).2⟩
  have high := sub_length_left_nodup (pn.filter f) (fun {z} m => cover z (List.mem_filter.mp m).2)
  have labels := EdgeLists.subLength (labels_nodup doubleTag_unique_pair pn) (Alternating.enum_nodup D.length)
    (fun {z} _ => Alternating.enum_mem z)
  simp only [Alternating.enum_length] at labels
  refine ⟨?_,high,labels⟩
  cases p with
  | nil => cases ph
  | cons x t =>
    have eq : x=a := Option.some.inj ph
    subst x
    exact weighted_route_balance @loc pc pt

theorem no_picked_direct_at_zero {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {p : List (CoreV k n)} (cost : countDirect (coreHigh G A) p=0)
    {a b : CoreV k n} (ah : coreHigh G A a=true) (bh : coreHigh G A b=true) :
    picked p a b≠true := by
  intro m
  let M := (steps p).filter (fun e => coreHigh G A e.1 && coreHigh G A e.2)
  have z : M.length=0 := (count_direct_as_steps (coreHigh G A) p).symm.trans cost
  rcases picked_iff.mp m with m|m
  · have h : (a,b)∈M := List.mem_filter.mpr ⟨m,by simp [ah,bh]⟩
    have t := List.length_pos_of_mem h
    omega
  · have h : (b,a)∈M := List.mem_filter.mpr ⟨m,by simp [ah,bh]⟩
    have t := List.length_pos_of_mem h
    omega

theorem single_long_old_witness {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 18≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (th : ell=2*(highListOf G A vs).length)
    (one : (doubleEdges G A es).length=1)
    {a b : CoreV k n} (am : a∈highListOf G A vs) (bm' : b∈highListOf G A vs)
    (diff : a.1≠b.1) (miss : ¬G.adj a b) :
    ∃ p : List (CoreV k n), p.Nodup ∧ chain (Induced G.adj A) p ∧
      p.head?=some a ∧ p.getLast?=some b ∧ ell=p.length ∧
      countDirect (coreHigh G A) p=0 ∧
      (∀ x∈highListOf G A vs,x∈p.filter (coreHigh G A)) ∧
      (routeLabels (doubleTag (doubleEdges G A es)) p).length=1 ∧
      chain (Contract (fun a b => picked p a b=true ∧ Induced G.adj A a b)
        (fun z => coreHigh G A z=false)) (p.filter (coreHigh G A)) ∧
      (p.filter (coreHigh G A)).head?=some a ∧ (p.filter (coreHigh G A)).getLast?=some b := by
  have lim : 2*(highListOf G A vs).length+(doubleEdges G A es).length≤ell+2 := by omega
  obtain ⟨p,nd,ch,h,t,len,cost,cover,proj⟩ :=
    actual_project_old_ends sat (by omega) bm vn all big ex lim am bm' diff miss
  obtain ⟨w,N,D⟩ := actual_route_weight_summary ex all nd ch h t
  have ah := coreHigh_iff.mpr (mem_high_list.mp am).2
  have bh := coreHigh_iff.mpr (mem_high_list.mp bm').2
  have a₁ : highBit (coreHigh G A) a=1 := by simp [highBit,ah]
  have b₁ : highBit (coreHigh G A) b=1 := by simp [highBit,bh]
  rw [a₁,b₁] at w
  exact ⟨p,nd,ch,h,t,by omega,by omega,cover,by omega,proj⟩

namespace Skeleton

theorem single_long_endpoint_degrees {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (sum : ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=1)
    {e : CoreV k n×CoreV k n} (em : e∈doubleEdges G A es) :
    let j := Q.get (.double e)
    (Q.jointDegree j.a=4 ∧ Q.jointDegree j.b=3) ∨
    (Q.jointDegree j.a=3 ∧ Q.jointDegree j.b=4) := by
  let j := Q.get (.double e)
  let X := highListOf G A vs
  let g := fun x => Q.jointDegree x-3
  have sm : (X.map g).sum=1 := sum
  have nd : X.Nodup := (inside_nd vn A).filter _
  obtain ⟨a,am,b,bm',_,apos,bpos,ae,be⟩ := Q.actual_double_old_pair all em
  subst a
  subst b
  have apos : 1≤degreeAt Q.extraEdges j.a := apos
  have bpos : 1≤degreeAt Q.extraEdges j.b := bpos
  have na : j.a∈X := am
  have nb : j.b∈X := bm'
  have trueThread := Q.sound _ (Q.extraSub _ (Q.doubleIn e.1 e.2 em))
  have distinct : j.a≠j.b := localThread_distinct trueThread
  have le := sum_two_cost nd g na nb distinct
  change Q.jointDegree j.a-3+(Q.jointDegree j.b-3)≤_ at le
  have lo := Q.simple_min_two sat (by omega) bm vn big five
  have la := lo j.a na
  have lb := lo j.b nb
  have aa : 3≤Q.jointDegree j.a := by unfold jointDegree; omega
  have bb : 3≤Q.jointDegree j.b := by unfold jointDegree; omega
  change (Q.jointDegree j.a=4 ∧ Q.jointDegree j.b=3) ∨ (Q.jointDegree j.a=3 ∧ Q.jointDegree j.b=4)
  by_cases ac : Q.jointDegree j.a=3
  · have bd : Q.jointDegree j.b≠3 := by
      intro bc
      have no := exclude_actual_bad_ports sat (by omega) bm vn all big five ex Q
      unfold jointDegree at ac bc
      apply no e.1 e.2 em
      change degreeAt Q.simpleEdges j.a=2 ∧ degreeAt Q.extraEdges j.a=1 ∧
        degreeAt Q.simpleEdges j.b=2 ∧ degreeAt Q.extraEdges j.b=1
      exact ⟨by omega,by omega,by omega,by omega⟩
    exact Or.inr ⟨ac,by omega⟩
  · exact Or.inl ⟨by omega,by omega⟩

#print axioms single_long_endpoint_degrees
end Skeleton
#print axioms actual_route_weight_summary
#print axioms no_picked_direct_at_zero
#print axioms single_long_old_witness
end LowerPath
end LongCyclePartite



