import SparseGraph

namespace LongCyclePartite
namespace SparseTransfer
variable {L k n : Nat} (D : Data L k n)

private noncomputable def project (x : Vertex k n) : Fin L := by
  classical
  exact if s : ∃ c, D.embed c = x then Classical.choose s else ⟨0,by have := D.size; omega⟩

private theorem project_eq {x : Vertex k n} (s : ∃ c, D.embed c = x) :
    D.embed (project D x) = x := by
  rw [project, dif_pos s]
  exact Classical.choose_spec s

private theorem project_chain (p : List (Vertex k n))
    (all : ∀ v ∈ p, ∃ c, D.embed c = v) (ch : chain (graph D).adj p) :
    chain (D.adj) (p.map (project D)) := by
  induction p with
  | nil => trivial
  | cons x r ih =>
    cases r with
    | nil => trivial
    | cons y q =>
      refine ⟨?_, ih (fun v hv => all v (List.mem_cons_of_mem _ hv)) ch.2⟩
      apply core_reflect D
      rw [project_eq D (all x (by simp)), project_eq D (all y (by simp))]
      exact ch.1

theorem no_long_cycle : ¬longCycle (graph D).adj L := by
  classical
  intro hc
  obtain ⟨p,x,y,nd,ch,hx,hy,close,hl,sz⟩ := hc
  have all : ∀ v ∈ p, ∃ c, D.embed c = v := by
    intro v hv
    by_cases h : ∃ c, D.embed c = v
    · exact h
    · have lf : leaf D v := fun c e => h ⟨c,e⟩
      obtain ⟨l,r,el,er,ne⟩ := cycle_vertices_two (graph D).symmetric nd ch hx hy close sz v hv
      exact False.elim (ne ((leaf_unique D lf el).trans (leaf_unique D lf er).symm))
  apply D.forbids
  have hx' : x ∈ p := by
    cases p with
    | nil => cases hx
    | cons a r => simp at hx; simp [hx]
  have hy' := getLast_mem hy
  refine ⟨p.map (project D),project D x,project D y, ?_,project_chain D p all ch,?_,?_,?_,?_,?_⟩
  · change List.Pairwise (fun a b => a ≠ b) (p.map (project D))
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij eq
    have ei := project_eq D (all p[i] (List.getElem_mem hi))
    have ej := project_eq D (all p[j] (List.getElem_mem hj))
    have neq := (List.pairwise_iff_getElem.mp nd) i j hi hj hij
    exact neq (ei.symm.trans ((congrArg (D.embed) eq).trans ej))
  · simpa [List.head?_map,hx]
  · simpa [List.getLast?_map,hy]
  · apply core_reflect D
    rw [project_eq D (all y hy'),project_eq D (all x hx')]
    exact close
  · simpa
  · simpa

theorem all_nonedge_paths : ∀ x y, x.1 ≠ y.1 → ¬(graph D).adj x y →
    longPath (graph D).adj L x y := by
  classical
  let R := (graph D).adj
  have trail : ∀ {i u b}, longPath (D.adj) i u b →
      ∃ (l : List (Vertex k n)), l.Nodup ∧ chain R l ∧
        l.head? = some (D.embed u) ∧ l.getLast? = some (D.embed b) ∧ i ≤ l.length ∧
        (∀ v ∈ l, ∃ c, D.embed c = v) := by
    intro i a b tt
    obtain ⟨l,nd,ch,hs,he,sz⟩ := tt
    refine ⟨l.map (D.embed), ?_,chain_map (D.embed) (core_lift D) l ch,?_,?_,?_,?_⟩
    · exact List.Pairwise.map (D.embed) (fun u v ne eb => ne (D.inj eb)) nd
    · simpa [List.head?_map,hs]
    · simpa [List.getLast?_map,he]
    · simpa
    · intro v mem
      obtain ⟨c, _, eq⟩ := List.mem_map.mp mem
      exact ⟨c,eq⟩
  have liftCore : ∀ {i u b}, longPath (D.adj) i u b →
      longPath R i (D.embed u) (D.embed b) := by
    intro i a b t
    obtain ⟨l,nd,ch,hs,he,sz,_⟩ := trail t
    exact ⟨l,nd,ch,hs,he,sz⟩
  have prependLeaf : ∀ {i x b}, leaf D x →
      longPath (D.adj) i (root D x) b →
      longPath R (i+1) x (D.embed b) := by
    intro i x b lx t
    obtain ⟨l,nd,ch,hs,he,sz,all⟩ := trail t
    refine ⟨x::l,List.nodup_cons.mpr ⟨?_,nd⟩,
      chain_prepend ch hs (attach_edge D lx),rfl,?_,by simpa using Nat.succ_le_succ sz⟩
    · intro hm
      obtain ⟨c,ec⟩ := all x hm
      exact lx c ec
    · rw [List.getLast?_cons,he]
      rfl
  have oneLeaf : ∀ {x y : Vertex k n}, leaf D x → (∃ c, D.embed c = y) →
      x.1 ≠ y.1 → ¬R x y → longPath R L x y := by
    intro x y lx core cross non
    obtain ⟨c,rfl⟩ := core
    have sz : L = (L-1)+1 := by have := D.size; omega
    have key : root D x ≠ c := by
      intro e
      exact non (by simpa [e] using attach_edge D lx)
    exact path_weaken (Nat.le_of_eq sz) (prependLeaf lx (D.leaf_path _ _ cross.symm key))
  intro x y cross non
  by_cases cx : ∃ c, D.embed c = x
  · by_cases cy : ∃ c, D.embed c = y
    · obtain ⟨cx,rfl⟩ := cx
      obtain ⟨cy,rfl⟩ := cy
      exact liftCore (D.missing _ _ cross (fun e => non (core_lift D e)))
    · apply path_reverse (graph D).symmetric
      exact oneLeaf (fun c e => cy ⟨c,e⟩) cx cross.symm (fun e => non ((graph D).symmetric e))
  · have lx : leaf D x := fun c e => cx ⟨c,e⟩
    by_cases cy : ∃ c, D.embed c = y
    · exact oneLeaf lx cy cross non
    · have ly : leaf D y := fun c e => cy ⟨c,e⟩
      obtain ⟨l,nd,ch,hs,he,sz,all⟩ := trail (D.supports_path _ _ cross)
      have ndx : x ∉ l := fun mem => cx (all x mem)
      have ndy : y ∉ x::l := by
        intro mem
        rcases List.mem_cons.mp mem with e|m
        · exact cross (congrArg Prod.fst e.symm)
        · exact cy (all y m)
      have hlast : (x::l).getLast? = some (D.embed (root D y)) := by
        rw [List.getLast?_cons,he]
        rfl
      refine ⟨(x::l)++[y],Alternating.nodup_add_last _ _ ndy (List.nodup_cons.mpr ⟨ndx,nd⟩),
        chain_append_one (chain_prepend ch hs (attach_edge D lx)) hlast
          ((graph D).symmetric (attach_edge D ly)),?_,?_,?_⟩
      · rfl
      · rw [List.getLast?_append]; rfl
      · simp at sz ⊢
        omega

theorem transfer_saturated : saturated (graph D) L :=
  saturated_of_path_witnesses _ D.size (no_long_cycle D) (all_nonedge_paths D)

#print axioms transfer_saturated
end SparseTransfer
end LongCyclePartite