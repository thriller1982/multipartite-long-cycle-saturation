import LowerThreadEnds

namespace LongCyclePartite
namespace LowerPath

private theorem triple_filter_pos {V : Type} {R : V → V → Prop} (high : V → Bool)
    (step : ∀ {a b c}, a≠c → R a b → R b c → high a || high b || high c)
    {a b c : V} (ne : a≠c) (ab : R a b) (bc : R b c) :
    1 ≤ ([a,b,c].filter high).length := by
  have q := step ne ab bc
  cases h₁ : high a <;> cases h₂ : high b <;> cases h₃ : high c <;> simp_all

theorem path_length_of_no_three_lows {V : Type} {R : V → V → Prop} (high : V → Bool)
    (step : ∀ {a b c}, a≠c → R a b → R b c → high a || high b || high c)
    (p : List V) (nd : p.Nodup) (c : chain R p) :
    p.length ≤ 3*(p.filter high).length+2 := by
  match p with
  | [] => simp
  | [a] => simp
  | [a,b] => simp
  | a::b::d::t =>
    have ne : a≠d := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have pos := triple_filter_pos high step ne c.1 c.2.1
    have ndt := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2
    have ct := chain_right [a,b,d] t c
    have h := path_length_of_no_three_lows high @step t ndt ct
    change ([a,b,d]++t).length ≤ 3*((([a,b,d]++t).filter high).length)+2
    rw [List.filter_append,List.length_append,List.length_append]
    change 3 + t.length ≤ 3 * (([a,b,d].filter high).length+(t.filter high).length)+2
    omega
termination_by p.length

noncomputable def blockHigh {V : Type} (R : V → V → Prop) (x : V) : Bool := by
  classical
  exact decide (¬LowAt R x)

theorem blockHigh_iff {V : Type} {R : V → V → Prop} {x : V} :
    blockHigh R x = true ↔ ¬LowAt R x := by
  classical
  simp [blockHigh]

theorem actual_block_short_path_if_few_high {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (large : 5 ≤ ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {L : List (Vertex k n)} (ln : L.Nodup) (memA : ∀ q, q∈L ↔ A q) (size : 5≤L.length)
    (few : (L.filter (blockHigh (Induced G.adj A))).length ≤ 4)
    {u v : Vertex k n} (ua : A u) (va : A v)
    {p : List (Vertex k n)} (nd : p.Nodup) (c : chain G.adj p)
    (hs : p.head? = some u) (he : p.getLast? = some v) : p.length ≤ 14 := by
  let B := Induced G.adj A
  let high := blockHigh B
  have incl := maximal_robust_contains_path G.symmetric bm nd c hs he ua va
  have chainB := chain_induced p c incl
  have step : ∀ {a b d}, a≠d → B a b → B b d → high a || high b || high d := by
    intro a b d ne ab bd
    by_cases ha : high a
    · simp [ha]
    by_cases hb : high b
    · simp [hb]
    by_cases hd : high d
    · simp [hd]
    have low : ∀ {x}, ¬(high x) → LowAt B x :=
      fun h => Classical.byContradiction (fun q => h (blockHigh_iff.mpr q))
    exact False.elim (actual_block_no_three_lows sat large bm ln (fun q m => (memA q).mp m) size
      ab bd ne (low ha) (low hb) (low hd))
  have h := path_length_of_no_three_lows high @step p nd chainB
  have cnt := sub_length_left_nodup (nd.filter high) (r:=L.filter high) (fun {x} ma => by
    obtain ⟨px,hx⟩ := List.mem_filter.mp ma
    exact List.mem_filter.mpr ⟨(memA x).mpr (incl x px),hx⟩)
  change (L.filter high).length ≤ 4 at few
  omega

theorem actual_block_complete_if_few_high {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (large : 15 ≤ ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {L : List (Vertex k n)} (ln : L.Nodup) (memA : ∀ q, q∈L ↔ A q) (size : 5≤L.length)
    (few : (L.filter (blockHigh (Induced G.adj A))).length ≤ 4)
    {u v : Vertex k n} (ua : A u) (va : A v) (ne : u.1≠v.1) : G.adj u v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,nd,c,hs,he,len⟩ := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ ne no)
  have short := actual_block_short_path_if_few_high sat (by omega) bm ln memA size few ua va nd c hs he
  omega

#print axioms path_length_of_no_three_lows
#print axioms actual_block_complete_if_few_high
end LowerPath
end LongCyclePartite