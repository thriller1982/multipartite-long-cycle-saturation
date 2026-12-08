import EvenGraph

namespace LongCyclePartite
namespace EvenHost
open OddHost (support)
open OneChord (bzero bone zero_ne_one)
variable {h k n : Nat} (P : Params h k n)

private noncomputable def project (x : Vertex k n) : C h := by
  classical
  exact if s : ∃ c, embed P c = x then Classical.choose s else .inr ⟨0, Nat.zero_lt_succ _⟩

private theorem project_eq {x : Vertex k n} (s : ∃ c, embed P c = x) :
    embed P (project P x) = x := by
  rw [project, dif_pos s]
  exact Classical.choose_spec s

private theorem project_chain (p : List (Vertex k n))
    (all : ∀ v ∈ p, ∃ c, embed P c = v) (ch : chain (graph P).adj p) :
    chain (OneChord.R h) (p.map (project P)) := by
  induction p with
  | nil => trivial
  | cons x r ih =>
    cases r with
    | nil => trivial
    | cons y q =>
      refine ⟨?_, ih (fun v hv => all v (List.mem_cons_of_mem _ hv)) ch.2⟩
      apply core_reflect P
      rw [project_eq P (all x (by simp)), project_eq P (all y (by simp))]
      exact ch.1

theorem no_long_cycle : ¬longCycle (graph P).adj (2*h+2) := by
  classical
  intro hc
  obtain ⟨p,x,y,nd,ch,hx,hy,close,hl,sz⟩ := hc
  have all : ∀ v ∈ p, ∃ c, embed P c = v := by
    intro v hv
    by_cases h : ∃ c, embed P c = v
    · exact h
    · have lf : leaf P v := fun c e => h ⟨c,e⟩
      obtain ⟨l,r,el,er,ne⟩ := cycle_vertices_two (graph P).symmetric nd ch hx hy close sz v hv
      exact False.elim (ne ((leaf_unique P lf el).trans (leaf_unique P lf er).symm))
  apply OneChord.forbids_long_cycle (bzero h) (bone h)
  have hx' : x ∈ p := by
    cases p with
    | nil => cases hx
    | cons a r => simp at hx; simp [hx]
  have hy' := getLast_mem hy
  refine ⟨p.map (project P),project P x,project P y, ?_,project_chain P p all ch,?_,?_,?_,?_,?_⟩
  · change List.Pairwise (fun a b => a ≠ b) (p.map (project P))
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij eq
    have ei := project_eq P (all p[i] (List.getElem_mem hi))
    have ej := project_eq P (all p[j] (List.getElem_mem hj))
    have neq := (List.pairwise_iff_getElem.mp nd) i j hi hj hij
    exact neq (ei.symm.trans ((congrArg (embed P) eq).trans ej))
  · simpa [List.head?_map,hx]
  · simpa [List.getLast?_map,hy]
  · apply core_reflect P
    rw [project_eq P (all y hy'),project_eq P (all x hx')]
    exact close
  · simpa
  · simpa

theorem all_nonedge_paths : ∀ x y, x.1 ≠ y.1 → ¬(graph P).adj x y →
    longPath (graph P).adj (2*h+2) x y := by
  classical
  let R := (graph P).adj
  have trail : ∀ {i a b}, longPath (OneChord.R h) i a b →
      ∃ (l : List (Vertex k n)), l.Nodup ∧ chain R l ∧
        l.head? = some (embed P a) ∧ l.getLast? = some (embed P b) ∧ i ≤ l.length ∧
        (∀ v ∈ l, ∃ c, embed P c = v) := by
    intro i a b tt
    obtain ⟨l,nd,ch,hs,he,sz⟩ := tt
    refine ⟨l.map (embed P), ?_,chain_map (embed P) (core_lift P) l ch,?_,?_,?_,?_⟩
    · exact List.Pairwise.map (embed P) (fun u v ne eb => ne (embed_inj P eb)) nd
    · simpa [List.head?_map,hs]
    · simpa [List.getLast?_map,he]
    · simpa
    · intro v mem
      obtain ⟨c, _, eq⟩ := List.mem_map.mp mem
      exact ⟨c,eq⟩
  have liftCore : ∀ {i a b}, longPath (OneChord.R h) i a b →
      longPath R i (embed P a) (embed P b) := by
    intro i a b t
    obtain ⟨l,nd,ch,hs,he,sz,_⟩ := trail t
    exact ⟨l,nd,ch,hs,he,sz⟩
  have prependLeaf : ∀ {i x b}, leaf P x →
      longPath (OneChord.R h) i (root P x) b →
      longPath R (i+1) x (embed P b) := by
    intro i x b lx t
    obtain ⟨l,nd,ch,hs,he,sz,all⟩ := trail t
    refine ⟨x::l,List.nodup_cons.mpr ⟨?_,nd⟩,
      chain_prepend ch hs (attach_edge P lx),rfl,?_,by simpa using Nat.succ_le_succ sz⟩
    · intro hm
      obtain ⟨c,ec⟩ := all x hm
      exact lx c ec
    · rw [List.getLast?_cons,he]
      rfl
  have oneLeaf : ∀ {x y : Vertex k n}, leaf P x → (∃ c, embed P c = y) →
      ¬R x y → longPath R (2*h+2) x y := by
    intro x y lx core non
    obtain ⟨c,rfl⟩ := core
    cases c with
    | inl a =>
      exact prependLeaf lx (OneChord.right_left P.hp (support P.hk P.hl x.1) a)
    | inr b =>
      have key : support P.hk P.hl x.1 ≠ b := by
        intro e
        exact non (by simpa [root,e] using attach_edge P lx)
      exact prependLeaf lx (OneChord.right_right (by have := P.hp; omega) _ _ key)
  intro x y cross non
  by_cases cx : ∃ c, embed P c = x
  · by_cases cy : ∃ c, embed P c = y
    · obtain ⟨cx,rfl⟩ := cx
      obtain ⟨cy,rfl⟩ := cy
      cases cx with
      | inl a =>
        cases cy with
        | inl b => exact False.elim (cross (same_a_part P a b))
        | inr b => exact False.elim (non (core_edge P (by trivial)))
      | inr a =>
        cases cy with
        | inl b => exact False.elim (non (core_edge P (by trivial)))
        | inr b =>
          by_cases az : a = bzero h
          · subst a
            have bz : b ≠ bzero h := fun e => cross (e ▸ rfl)
            have bo : b ≠ bone h := fun e => non (e ▸ chord P)
            exact path_reverse (graph P).symmetric
              (liftCore (OneChord.missing_core_path (by have := P.hp; omega) b bz bo))
          · by_cases bz : b = bzero h
            · subst b
              have ao : a ≠ bone h := fun e => non (e ▸ (graph P).symmetric (chord P))
              exact liftCore (OneChord.missing_core_path (by have := P.hp; omega) a az ao)
            · exact False.elim (cross (b_same_part P az bz))
    · apply path_reverse (graph P).symmetric
      exact oneLeaf (fun c e => cy ⟨c,e⟩) cx (fun e => non ((graph P).symmetric e))
  · have lx : leaf P x := fun c e => cx ⟨c,e⟩
    by_cases cy : ∃ c, embed P c = y
    · exact oneLeaf lx cy non
    · have ly : leaf P y := fun c e => cy ⟨c,e⟩
      have neq := roots_ne P cross
      have idiff : support P.hk P.hl x.1 ≠ support P.hk P.hl y.1 := by
        intro e
        exact neq (congrArg Sum.inr e)
      obtain ⟨l,nd,ch,hs,he,sz,all⟩ := trail (OneChord.right_right (by have := P.hp; omega) _ _ idiff)
      have ndx : x ∉ l := fun mem => cx (all x mem)
      have ndy : y ∉ x::l := by
        intro mem
        rcases List.mem_cons.mp mem with e|m
        · exact cross (congrArg Prod.fst e.symm)
        · exact cy (all y m)
      have hlast : (x::l).getLast? = some (embed P (root P y)) := by
        rw [List.getLast?_cons,he]
        rfl
      refine ⟨(x::l)++[y],Alternating.nodup_add_last _ _ ndy (List.nodup_cons.mpr ⟨ndx,nd⟩),
        chain_append_one (chain_prepend ch hs (attach_edge P lx)) hlast
          ((graph P).symmetric (attach_edge P ly)),?_,?_,?_⟩
      · rfl
      · rw [List.getLast?_append]; rfl
      · simp at sz ⊢
        omega

theorem even_saturated : saturated (graph P) (2*h+2) :=
  saturated_of_path_witnesses _ (by have := P.hp; omega) (no_long_cycle P) (all_nonedge_paths P)

#print axioms even_saturated
end EvenHost
end LongCyclePartite