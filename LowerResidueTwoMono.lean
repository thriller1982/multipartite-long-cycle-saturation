import LowerResidueTwoDefectOneMixed

namespace LongCyclePartite
namespace LowerPath

theorem tight_no_mixed_old_mono {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 4≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (no : doubleEdges G A es=[])
    (th : ell=2*(highListOf G A vs).length) (big : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (low : ∃ y,y∈lowList G A vs)
    (nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v →
      Induced G.adj A u v → LowAt (Induced G.adj A) z →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False)
    {a b : CoreV k n} (am : a∈highListOf G A vs) (bm' : b∈highListOf G A vs) :
    a.1=b.1 := by
  let B := Induced G.adj A
  let f := coreHigh G A
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  obtain ⟨y,p,_,c,mem⟩ := tight_has_projected_hamilton sat bm vn all ex no th big five low
  have rs : ∀ {a b}, ProperVia B f y a b → ProperVia B f y b a := proper_via_symm @sym
  have walk := walk_between_members @rs c (fun i ht => (mem i).mp ht) ((mem a).mpr am) ((mem b).mpr bm')
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,j,ij,ic,jc,im,jm⟩ := walk_crosses (A:=fun t => a.1=t.1) walk rfl diff
  exact jc (ic.trans (no_mixed_via_same_color sat el bm @nomix
    (coreHigh_iff.mpr (mem_high_list.mp im).2) (coreHigh_iff.mpr (mem_high_list.mp jm).2) ij))

theorem old_mono_gives_alternates {k n : Nat}
    {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {vs : List (CoreV k n)} (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (no : doubleEdges G A es=[])
    (mono : ∀ {a b}, a∈highListOf G A vs → b∈highListOf G A vs → a.1=b.1)
    {a b : CoreV k n} (ab : Induced G.adj A a b) :
    Alternates (Induced G.adj A) (coreHigh G A) a b := by
  refine ⟨ab,?_⟩
  intro ne
  cases fa : coreHigh G A a
  · have fb : coreHigh G A b=false := ne.symm.trans fa
    exact no_edge_between_lows ex no ab ((coreLow_iff ab.2.1).mp fa) ((coreLow_iff ab.2.2).mp fb)
  · have fb : coreHigh G A b=true := ne.symm.trans fa
    have aa := (coreHigh_iff.mp fa).2
    have bb := (coreHigh_iff.mp fb).2
    exact G.partite ab.1 (mono (mem_high_list.mpr ⟨all _,ab.2.1,aa⟩) (mem_high_list.mpr ⟨all _,ab.2.2,bb⟩))

theorem two_color_exact_rank_impossible {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 18≤ell)
    (hk : 3≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (has : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ t,t∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    (same : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length)
    {c d : Fin k} (colors : ∀ t,A t → t.1=c ∨ t.1=d) (even : ∃ q,ell=2*q) : False := by
  obtain ⟨e,_,em⟩ := exists_outside_roster (r:=[c,d])
    (Alternating.enum_nodup k) (by simp [Alternating.enum_length]; omega)
  have ec : e≠c := fun h => em (by simp [h])
  have ed : e≠d := fun h => em (by simp [h])
  let x : CoreV k n := (e,⟨0,hn⟩)
  have hasCopy := has; obtain ⟨v,_,_,va,_⟩ := hasCopy
  have third : ∀ t,A t → x.1≠t.1 := by
    intro t ta eq
    exact (colors t ta).elim (fun h => ec (eq.trans h)) (fun h => ed (eq.trans h))
  have out : ∀ {a b}, G.adj a b → ¬(A a ∧ A b) → Bridge G.adj a b :=
    equal_rank_external_edges_are_bridges G sat (by omega) hn has vn all ex
      (by rw [Nat.add_comm vs.length]; exact same)
  obtain ⟨a,aa,br⟩ := third_vertex_bridge_contact G sat (by omega) (by omega) hn va third @out
  exact degree_two_guest_impossible sat el bm has (fun h => third x h rfl) aa br third colors even

#print axioms tight_no_mixed_old_mono
#print axioms old_mono_gives_alternates
#print axioms two_color_exact_rank_impossible
end LowerPath
end LongCyclePartite



