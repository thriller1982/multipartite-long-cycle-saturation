import LowerEvenWitness

namespace LongCyclePartite
namespace LowerPath

private theorem sum_const_degree_lower {V : Type} (f : V → Nat) (c : Nat)
    (l : List V) (ge : ∀ x∈l,c≤f x) : c*l.length≤(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have u := ge a (by simp)
    have v := ih (fun x hx => ge x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem large_block_dense_strict {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n) (el : 16≤ell)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (has : HasThree A)
    (large : ell≤(insideList vs A).length)
    (casesD : (highListOf G A vs).length≤4 ∨ ∀ x, A x → ¬LowAt (Induced G.adj A) x) :
    (ell+3)/4+1+vs.length≤es.length := by
  let L := insideList vs A
  let E := edgeInsideList es A
  have ln : L.Nodup := inside_nd vn A
  have memA : ∀ x, x∈L ↔ A x :=
    fun x => ⟨fun h => (inside_mem.mp h).2,fun b => inside_mem.mpr ⟨all _,b⟩⟩
  have ir : ∀ {x y}, G.adj x y → x≠y := fun e h => G.partite e (congrArg Prod.fst h)
  change ell≤L.length at large
  have size : 5≤(insideList vs A).length := by simpa [L] using (show 5≤L.length from by omega)
  have lift := actual_block_rank_lower G sat hk hn has vn all exactE
  change vs.length+E.length≤L.length+es.length at lift
  rcases casesD with few|none
  · have c : 2*(L.length-2)≤E.length := by
      apply complete_part_cost ln (edge_inside_nd exactE.1 A) (by omega) Prod.fst
      · intro x xm
        obtain ⟨a,b,ea,eb,ab⟩ := roster_robust_min_two bm.1 ir ln
          (fun q qm => (memA q).mp qm) (by omega) ((memA x).mp xm)
        exact ⟨a,(memA a).mpr ea.2.2,b,(memA b).mpr eb.2.2,ab,G.partite ea.1,G.partite eb.1⟩
      · intro x xm y ym ne
        have xa := (memA x).mp xm
        have ya := (memA y).mp ym
        have e := actual_block_complete_if_few_high sat (by omega) bm ln memA
          (by omega) few xa ya ne
        exact (induced_edges_complete exactE A _ _).mp ⟨e,xa,ya⟩
    omega
  · have g : ∀ x∈L, 3≤degreeAt E x := by
      intro x xm
      have xa := (memA x).mp xm
      exact Skeleton.high_min_three bm vn size exactE x (mem_high_list.mpr ⟨all x,xa,none x xa⟩)
    have h := sum_const_degree_lower (degreeAt E) 3 L g
    rw [degree_sum ln E (fun e em =>
      ⟨(memA _).mpr (edge_inside_mem.mp em).2.1,(memA _).mpr (edge_inside_mem.mp em).2.2⟩)] at h
    omega

#print axioms large_block_dense_strict
end LowerPath
end LongCyclePartite