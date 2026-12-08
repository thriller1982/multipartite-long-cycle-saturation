import LowerResidueTwoProjection
import FlowerCycleRoster

namespace LongCyclePartite
namespace LowerPath
open FlowerBase.InsertPath (steps steps_endpoints steps_nodup steps_oriented steps_no_loop
  picked picked_iff degree_plus_ends)

theorem picked_ne {V : Type} [BEq V] [LawfulBEq V]
    {p : List V} (pn : p.Nodup) {x y : V} (h : picked p x y=true) : x≠y := by
  intro q
  subst y
  exact (picked_iff.mp h).elim (fun m => steps_no_loop pn (x,x) m rfl)
    (fun m => steps_no_loop pn (x,x) m rfl)

theorem neighbor_count_if_picked_two {V : Type} [BEq V] [LawfulBEq V]
    {p : List V} (pn : p.Nodup) {x a b : V}
    (xa : picked p x a=true) (xb : picked p x b=true) (ne : a≠b) :
    2≤degreeAt (steps p) x := by
  rw [degree_eq_neighborsIn (steps_no_loop pn)]
  exact two_members_length (neighborsIn_nodup (steps_nodup pn) (steps_oriented pn) x)
    (mem_neighborsIn.mpr (picked_iff.mp xa)) (mem_neighborsIn.mpr (picked_iff.mp xb)) ne

theorem path_endpoint_degree_le_one {V : Type} [BEq V] [LawfulBEq V]
    {p : List V} {a b x : V} (pn : p.Nodup)
    (h : p.head?=some a) (t : p.getLast?=some b)
    (side : x=a ∨ x=b) :
    degreeAt (steps p) x≤1 := by
  classical
  have eq := degree_plus_ends (x:=x) h t
  by_cases here : x∈p
  · rw [sum_hit_present pn here] at eq
    rcases side with rfl|rfl <;> simp [hit] at eq <;> omega
  · rw [sum_hit_absent here] at eq
    omega

theorem internal_path_two_of_roster {V : Type} [BEq V] [LawfulBEq V]
    {p : List V} (pn : p.Nodup) {a b x u v : V}
    (h : p.head?=some a) (t : p.getLast?=some b)
    (xm : x∈p) (xa : x≠a) (xb : x≠b)
    (ne : u≠v) (roster : ∀ y, picked p x y=true → y=u ∨ y=v) :
    picked p x u=true ∧ picked p x v=true := by
  have e := FlowerBase.InsertPath.internal_degree_two pn h t xm xa xb
  have d := FlowerBase.InsertPath.degree_as_filter_roster pn (x:=x)
    (N:=[u,v]) (by simp [ne]) (fun y m => by simpa using roster y m)
  rw [e] at d
  cases h1 : picked p x u <;> cases h2 : picked p x v <;> simp [h1,h2] at d ⊢

theorem forced_three_vertex_path {V : Type} [BEq V] [LawfulBEq V]
    {p : List V} (pn : p.Nodup) {a u b : V}
    (h : p.head?=some a) (t : p.getLast?=some b) (ab : a≠b)
    (um : u∈p) (ua : u≠a) (ub : u≠b)
    (roster : ∀ y, picked p u y=true → y=a ∨ y=b) :
    ∀ z∈p,z∈([a,u,b] : List V) := by
  classical
  let group : V→Prop := fun z => z∈([a,u,b] : List V)
  let paint : V→Bool := fun z => decide (group z)
  have uTo := internal_path_two_of_roster pn h t um ua ub ab roster
  have shield {u' v' : V} (uv : picked p u' v'=true) (inside : group u') :
      group v' := by
    change u'∈([a,u,b] : List V) at inside
    simp at inside
    by_cases out : group v'
    · exact out
    · exfalso
      have vu : v'≠u := fun e => out (by simp [group,e])
      rcases inside with rfl|rfl|rfl
      · have rank := neighbor_count_if_picked_two pn (path_picked_symmetric uTo.1) uv vu.symm
        have small := path_endpoint_degree_le_one pn h t (x:=u') (Or.inl rfl)
        omega
      · rcases roster v' uv with rfl|rfl <;> exact out (by simp [group])
      · have rank := neighbor_count_if_picked_two pn (path_picked_symmetric uTo.2) uv vu.symm
        have small := path_endpoint_degree_le_one pn h t (x:=u') (Or.inr rfl)
        omega
  have color : ∀ e∈steps p, paint e.1=paint e.2 := by
    rintro ⟨u',v'⟩ m
    have uv : picked p u' v'=true := picked_iff.mpr (Or.inl m)
    unfold paint
    by_cases hu : group u'
    · simp [hu,shield uv hu]
    · have hv : ¬group v' := fun h => hu (shield (path_picked_symmetric uv) h)
      simp [hu,hv]
  have am : a∈p := by
    cases p with
    | nil => cases h
    | cons x t => exact List.mem_cons.mpr (Or.inl (Option.some.inj h).symm)
  intro z m
  have h := FlowerBase.CycleCut.monochromatic_word paint color z m a am
  have pa : paint a=true := by simp [paint,group]
  have zt : paint z=true := h.trans pa
  simpa [paint,group] using zt

open FlowerBase.InsertPath (steps_chain)

theorem projected_forget {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {p : List (CoreV k n)} {u v : CoreV k n}
    (step : Contract (fun a b => picked p a b=true ∧ Induced G.adj A a b)
      (fun z => coreHigh G A z=false) u v) :
    Contract (Induced G.adj A) (LowAt (Induced G.adj A)) u v := by
  obtain ⟨uHi,vHi,ne,e⟩ := step
  have uh : coreHigh G A u=true := by cases h : coreHigh G A u <;> simp [h] at uHi ⊢
  have vh : coreHigh G A v=true := by cases h : coreHigh G A v <;> simp [h] at vHi ⊢
  refine ⟨(coreHigh_iff.mp uh).2,(coreHigh_iff.mp vh).2,ne,?_⟩
  rcases e with z|⟨a,al,ua,av⟩|⟨a,b,al,bl,ua,ab,bv⟩
  · exact Or.inl z.2
  · exact Or.inr (Or.inl ⟨a,(coreLow_iff ua.2.2.2).mp al,ua.2,av.2⟩)
  · exact Or.inr (Or.inr ⟨a,b,(coreLow_iff ua.2.2.2).mp al,(coreLow_iff bv.2.2.1).mp bl,
      ua.2,ab.2,bv.2⟩)

theorem no_edge_between_lows {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    {a b : CoreV k n} (ab : Induced G.adj A a b)
    (al : LowAt (Induced G.adj A) a) (bl : LowAt (Induced G.adj A) b) : False := by
  have r := (ex.2.2 a b).mp ab.1
  rcases r with m|m
  · have m' := double_mem.mpr ⟨m,ab.2.1,ab.2.2,al,bl⟩
    rw [empty] at m'; cases m'
  · have m' := double_mem.mpr ⟨m,ab.2.2,ab.2.1,bl,al⟩
    rw [empty] at m'; cases m'

theorem projected_unique_arm_direct {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    {p : List (CoreV k n)} {u a v z : CoreV k n}
    (cap : ∀ t, Induced G.adj A u t → t=v ∨ t=z ∨ t=a)
    (zl : NeighborPair (Induced G.adj A) z u v)
    (ha : ¬LowAt (Induced G.adj A) a) (hv : ¬LowAt (Induced G.adj A) v)
    (au : a≠u) (av : a≠v)
    (step : Contract (fun x y => picked p x y=true ∧ Induced G.adj A x y)
      (fun x => coreHigh G A x=false) u a) :
    picked p u a=true := by
  rcases step.2.2.2 with e|⟨w,wl,uw,wa⟩|⟨w,t,wl,tl,uw,wt,ta⟩
  · exact e.1
  · have low := (coreLow_iff uw.2.2.2).mp wl
    rcases cap w uw.2 with rfl|rfl|rfl
    · exact False.elim (hv low)
    · exact False.elim ((zl.2 _ wa.2).elim au av)
    · exact False.elim (ha low)
  · exact False.elim (no_edge_between_lows ex empty wt.2
      ((coreLow_iff wt.2.2.1).mp wl) ((coreLow_iff wt.2.2.2).mp tl))

theorem cross_old_arm_root {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n→Prop} (sat : saturated G ell) (el : 18≤ell)
    (bm : MaximalRobust G.adj A)
    {u z v a c : CoreV k n}
    (cap : ∀ t, Induced G.adj A u t → t=v ∨ t=z ∨ t=c)
    (arm : Arm (Induced G.adj A) u a c)
    (av : a≠v) (az : a≠z) (ne : u.1≠a.1) : a=c := by
  rcases arm with ⟨eq,_⟩|⟨_,uc,ca,pair⟩
  · exact eq.symm
  · have g : G.adj u a := by
      apply Classical.byContradiction
      intro no
      have sym : ∀ {x y}, Induced G.adj A x y → Induced G.adj A y x :=
        fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
      exact ne (degree_two_pair_same_part_in @sym (fun e => e.1) sat (by omega) uc ca no pair
        (maximal_robust_captures G.symmetric bm uc.2.1 ca.2.2))
    exact ((cap a ⟨g,uc.2.1,ca.2.2⟩).resolve_left av).resolve_left az

#print axioms projected_forget
#print axioms projected_unique_arm_direct
#print axioms cross_old_arm_root
#print axioms internal_path_two_of_roster
#print axioms forced_three_vertex_path
end LowerPath
end LongCyclePartite
