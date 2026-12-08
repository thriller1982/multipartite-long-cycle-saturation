import MatchGraph

namespace LongCyclePartite
namespace MatchHost
open MatchCore (Core Right R)
variable {a t i k n : Nat} {P : Params a t i k n} (S : Placement P)

private noncomputable def project (_S : Placement P) (x : Vertex k n) : Core a t i := by
  classical
  exact if s : ∃ c, embed P c = x then Classical.choose s else .inr (biso ⟨0,P.hi⟩)

private theorem project_eq {x : Vertex k n} (s : ∃ c, embed P c = x) :
    embed P (project S x) = x := by
  rw [project, dif_pos s]
  exact Classical.choose_spec s

private theorem project_chain (p : List (Vertex k n))
    (all : ∀ v ∈ p, ∃ c, embed P c = v) (ch : chain (graph S).adj p) :
    chain (MatchCore.R (a:=a)) (p.map (project S)) := by
  induction p with
  | nil => trivial
  | cons x r ih =>
    cases r with
    | nil => trivial
    | cons y q =>
      refine ⟨?_, ih (fun v hv => all v (List.mem_cons_of_mem _ hv)) ch.2⟩
      apply core_reflect S
      rw [project_eq S (all x (by simp)), project_eq S (all y (by simp))]
      exact ch.1

theorem no_long_cycle : ¬longCycle (graph S).adj (ell a t i) := by
  classical
  intro hc
  obtain ⟨p,x,y,nd,ch,hx,hy,close,hl,sz⟩ := hc
  have all : ∀ v ∈ p, ∃ c, embed P c = v := by
    intro v hv
    by_cases h : ∃ c, embed P c = v
    · exact h
    · have lf : leaf (P:=P) v := fun c e => h ⟨c,e⟩
      obtain ⟨l,r,el,er,ne⟩ := cycle_vertices_two (graph S).symmetric nd ch hx hy close sz v hv
      exact False.elim (ne ((leaf_unique S lf el).trans (leaf_unique S lf er).symm))
  have thr : ell a t i = 2*a+t+1 := by have := P.bal; unfold ell; omega
  apply MatchCore.forbids (a:=a) (t:=t) (i:=i)
  rw [← thr]
  have hx' : x ∈ p := by
    cases p with
    | nil => cases hx
    | cons a r => simp at hx; simp [hx]
  have hy' := getLast_mem hy
  refine ⟨p.map (project S),project S x,project S y, ?_,project_chain S p all ch,?_,?_,?_,?_,?_⟩
  · change List.Pairwise (fun a b => a ≠ b) (p.map (project S))
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij eq
    have ei := project_eq S (all p[i] (List.getElem_mem hi))
    have ej := project_eq S (all p[j] (List.getElem_mem hj))
    have neq := (List.pairwise_iff_getElem.mp nd) i j hi hj hij
    exact neq (ei.symm.trans ((congrArg (embed P) eq).trans ej))
  · simpa [List.head?_map,hx]
  · simpa [List.getLast?_map,hy]
  · apply core_reflect S
    rw [project_eq S (all y hy'),project_eq S (all x hx')]
    exact close
  · simpa
  · simpa

theorem all_nonedge_paths : ∀ x y, x.1 ≠ y.1 → ¬(graph S).adj x y →
    longPath (graph S).adj (ell a t i) x y := by
  classical
  let R := (graph S).adj
  have trail : ∀ {i u b}, longPath (MatchCore.R (a:=a)) i u b →
      ∃ (l : List (Vertex k n)), l.Nodup ∧ chain R l ∧
        l.head? = some (embed P u) ∧ l.getLast? = some (embed P b) ∧ i ≤ l.length ∧
        (∀ v ∈ l, ∃ c, embed P c = v) := by
    intro i a b tt
    obtain ⟨l,nd,ch,hs,he,sz⟩ := tt
    refine ⟨l.map (embed P), ?_,chain_map (embed P) (core_lift S) l ch,?_,?_,?_,?_⟩
    · exact List.Pairwise.map (embed P) (fun u v ne eb => ne (embed_inj P eb)) nd
    · simpa [List.head?_map,hs]
    · simpa [List.getLast?_map,he]
    · simpa
    · intro v mem
      obtain ⟨c, _, eq⟩ := List.mem_map.mp mem
      exact ⟨c,eq⟩
  have liftCore : ∀ {i u b}, longPath (MatchCore.R (a:=a)) i u b →
      longPath R i (embed P u) (embed P b) := by
    intro i a b t
    obtain ⟨l,nd,ch,hs,he,sz,_⟩ := trail t
    exact ⟨l,nd,ch,hs,he,sz⟩
  have prependLeaf : ∀ {i x b}, leaf (P:=P) x →
      longPath (MatchCore.R (a:=a)) i (root S x) b →
      longPath R (i+1) x (embed P b) := by
    intro i x b lx t
    obtain ⟨l,nd,ch,hs,he,sz,all⟩ := trail t
    refine ⟨x::l,List.nodup_cons.mpr ⟨?_,nd⟩,
      chain_prepend ch hs (attach_edge S lx),rfl,?_,by simpa using Nat.succ_le_succ sz⟩
    · intro hm
      obtain ⟨c,ec⟩ := all x hm
      exact lx c ec
    · rw [List.getLast?_cons,he]
      rfl
  have oneLeaf : ∀ {x y : Vertex k n}, leaf (P:=P) x → (∃ c, embed P c = y) →
      ¬R x y → longPath R (ell a t i) x y := by
    intro x y lx core non
    obtain ⟨c,rfl⟩ := core
    have sz : ell a t i = (a+2*t+i-1)+1 := by have := P.ha; unfold ell; omega
    rw [sz]
    cases c with
    | inl z =>
      exact prependLeaf lx (MatchPackets.right_left z P.bal (allowed_spare P _ (S.allowed_mem x.1)))
    | inr b =>
      have key : S.root x.1 ≠ b := by
        intro e
        exact non (by simpa [root,e] using attach_edge S lx)
      exact prependLeaf lx (MatchPackets.right_right P.bal P.hi key)
  intro x y cross non
  by_cases cx : ∃ c, embed P c = x
  · by_cases cy : ∃ c, embed P c = y
    · obtain ⟨cx,rfl⟩ := cx
      obtain ⟨cy,rfl⟩ := cy
      cases cx with
      | inl a =>
        cases cy with
        | inl b => exact False.elim (cross (same_a_part (P:=P) a b))
        | inr b => exact False.elim (non (core_edge S (by trivial)))
      | inr a =>
        cases cy with
        | inl b => exact False.elim (non (core_edge S (by trivial)))
        | inr b =>
          have different : MatchPackets.key a ≠ MatchPackets.key b := by
            intro eq
            have ne : a ≠ b := fun he => cross (he ▸ rfl)
            exact non (core_lift S (MatchPackets.chord_if_same eq ne))
          exact liftCore (MatchPackets.distinct_route P.bal different)
    · apply path_reverse (graph S).symmetric
      exact oneLeaf (fun c e => cy ⟨c,e⟩) cx (fun e => non ((graph S).symmetric e))
  · have lx : leaf (P:=P) x := fun c e => cx ⟨c,e⟩
    by_cases cy : ∃ c, embed P c = y
    · exact oneLeaf lx cy non
    · have ly : leaf (P:=P) y := fun c e => cy ⟨c,e⟩
      have idiff : S.root x.1 ≠ S.root y.1 := fun e => cross (S.inj e)
      obtain ⟨l,nd,ch,hs,he,sz,all⟩ := trail (MatchPackets.right_right (a:=a) P.bal P.hi idiff)
      have ndx : x ∉ l := fun mem => cx (all x mem)
      have ndy : y ∉ x::l := by
        intro mem
        rcases List.mem_cons.mp mem with e|m
        · exact cross (congrArg Prod.fst e.symm)
        · exact cy (all y m)
      have hlast : (x::l).getLast? = some (embed P (root S y)) := by
        rw [List.getLast?_cons,he]
        rfl
      refine ⟨(x::l)++[y],Alternating.nodup_add_last _ _ ndy (List.nodup_cons.mpr ⟨ndx,nd⟩),
        chain_append_one (chain_prepend ch hs (attach_edge S lx)) hlast
          ((graph S).symmetric (attach_edge S ly)),?_,?_,?_⟩
      · rfl
      · rw [List.getLast?_append]; rfl
      · simp at sz ⊢
        unfold ell
        omega

theorem matching_saturated : saturated (graph S) (ell a t i) :=
  saturated_of_path_witnesses _ (by have := P.ha; have := P.hi; unfold ell; omega)
    (no_long_cycle S) (all_nonedge_paths S)

#print axioms matching_saturated
end MatchHost
end LongCyclePartite