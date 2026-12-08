import LowerHighCount

namespace LongCyclePartite
namespace LowerPath

private theorem sum_const_lower {V : Type} (f : V → Nat) (c : Nat) (l : List V)
    (lo : ∀ x∈l, c≤f x) : c*l.length≤(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have u := lo a (by simp)
    have v := ih (fun x hx => lo x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    omega

private theorem erase_sum {V : Type} [BEq V] [LawfulBEq V] (f : V → Nat)
    {r : List V} {a : V} (am : a∈r) :
    (r.map f).sum = f a+((r.erase a).map f).sum := by
  induction r with
  | nil => cases am
  | cons b r rec =>
    by_cases eb : b=a
    · subst b
      simp
    · have atail := (List.mem_cons.mp am).resolve_left (Ne.symm eb)
      have er : (b::r).erase a = b::r.erase a := by
        simp [List.erase_cons,eb]
      rw [er]
      simp only [List.map_cons,List.sum_cons]
      rw [rec atail]
      omega

private theorem picked_sum_le {V : Type} [BEq V] [LawfulBEq V] (f : V → Nat)
    {l r : List V} (nd : l.Nodup) (sub : ∀ x∈l, x∈r) :
    (l.map f).sum ≤ (r.map f).sum := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
    have am := sub a (by simp)
    have h := ih (r:=r.erase a) nn (fun x xm =>
      (List.mem_erase_of_ne (show x≠a from fun eq => nm (eq ▸ xm))).mpr (sub x (List.mem_cons_of_mem _ xm)))
    rw [erase_sum f am]
    simp
    omega

private theorem block_rank_lift {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    {A : Vertex k n → Prop} (has : HasThree A) :
    vs.length + (edgeInsideList es A).length ≤ (insideList vs A).length + es.length := by
  let L := insideList vs A
  obtain ⟨a,_,_,aa,_⟩ := has
  have ne : L≠[] := by
    intro h
    have m : a∈L := inside_mem.mpr ⟨all a,aa⟩
    rw [h] at m
    cases m
  have con : ∀ a b, a∈vs → b∈vs → WalkOn G.adj (fun x => x∈vs) a b :=
    fun a b _ _ => walk_mono (host_connectivity hk hn sat a b) (fun x _ => all x)
  exact finite_rank_monotone vn exactE.1 con (fun _ _ h => (exactE.2.2 _ _).mp h)
    ne (inside_nd vn A) (edge_inside_nd exactE.1 A) (fun x _ => all x)
    (fun e h => (edge_inside_mem.mp h).1)
    (fun e h => ⟨inside_mem.mpr ⟨all _,(edge_inside_mem.mp h).2.1⟩,
      inside_mem.mpr ⟨all _,(edge_inside_mem.mp h).2.2⟩⟩)

theorem large_block_dense_if_few_high_or_no_low {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n) (el : 16≤ell)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A) (has : HasThree A)
    (large : ell ≤ (insideList vs A).length)
    (caseD : ((insideList vs A).filter (blockHigh (Induced G.adj A))).length ≤ 4 ∨
      ∀ x, A x → ¬ LowAt (Induced G.adj A) x) :
    (ell+3)/4+vs.length≤es.length := by
  let L := insideList vs A
  let E := edgeInsideList es A
  have ln : L.Nodup := inside_nd vn A
  have member : ∀ x, x∈L ↔ A x :=
    fun x => ⟨fun h => (inside_mem.mp h).2,fun b => inside_mem.mpr ⟨all _, b⟩⟩
  change ell≤L.length at large
  have size : 5≤L.length := by omega
  have irr : ∀ {x y}, G.adj x y → x≠y :=
    fun h e => G.partite h (congrArg Prod.fst e)
  have bc : ∀ {a b}, Induced G.adj A a b → (a,b)∈E ∨ (b,a)∈E := by
    intro a b edge
    rcases (exactE.2.2 _ _).mp edge.1 with h|h
    · exact Or.inl (edge_inside_mem.mpr ⟨h,edge.2.1,edge.2.2⟩)
    · exact Or.inr (edge_inside_mem.mpr ⟨h,edge.2.2,edge.2.1⟩)
  have lift := block_rank_lift G sat hk hn vn all exactE has
  change vs.length+E.length≤L.length+es.length at lift
  rcases caseD with few | none
  · have cost : 2*(L.length-2)≤E.length := by
      apply complete_part_cost ln (edge_inside_nd exactE.1 A) (by omega) Prod.fst
      · intro x xm
        obtain ⟨a,b,ea,eb,ab⟩ := roster_robust_min_two bm.1 irr ln
          (fun q qm => (member q).mp qm) (by omega) ((member x).mp xm)
        exact ⟨a,(member a).mpr ea.2.2,b,(member b).mpr eb.2.2,ab,G.partite ea.1,G.partite eb.1⟩
      · intro x xm y ym hxy
        have xa := (member x).mp xm
        have ya := (member y).mp ym
        exact bc ⟨actual_block_complete_if_few_high sat (by omega) bm ln member size few xa ya hxy,xa,ya⟩
    change ell≤L.length at large
    omega
  · classical
    have minThree : ∀ x∈L, 3≤degreeAt E x := by
      intro x xm
      have xa := (member x).mp xm
      rcases actual_block_degree_split bm.1 irr ln (fun q h => (member q).mp h) (by omega) xa with lo|hi
      · exact False.elim (none x xa lo)
      obtain ⟨a,b,c,ea,eb,ec,ab,ac,bb⟩ := hi
      let f := fun t => if (x,t)∈E then (x,t) else (t,x)
      have fm : ∀ {t}, Induced G.adj A x t → f t ∈ E := by
        intro t e
        by_cases h : (x,t)∈E
        · simpa [f,h] using h
        · simpa [f,h] using (bc e).resolve_left h
      have inj : ∀ {y z}, Induced G.adj A x y → Induced G.adj A x z → f y=f z → y=z := by
        intro y z hy hz h
        by_cases ey : (x,y)∈E <;> by_cases ez : (x,z)∈E <;> simp [f,ey,ez] at h
        · exact h
        · exact False.elim (irr hz.1 h.1)
        · exact False.elim (irr hy.1 h.1.symm)
        · exact h
      have nab : f a≠f b := fun h => ab (inj ea eb h)
      have nac : f a≠f c := fun h => ac (inj ea ec h)
      have nbc : f b≠f c := fun h => bb (inj eb ec h)
      have nd : ([f a,f b,f c]).Nodup := by simp [nab,nac,nbc]
      let weight := fun t : Vertex k n×Vertex k n => hit x t.1+hit x t.2
      have ge : ∀ t, 1 ≤ weight (f t) := by
        intro t
        by_cases h : (x,t)∈E <;> simp [weight,f,h,hit]
      have h := picked_sum_le weight nd (r:=E) (fun t m => by
        simp at m
        rcases m with rfl|rfl|rfl
        · exact fm ea
        · exact fm eb
        · exact fm ec)
      have h3 := sum_const_lower weight 1 [f a,f b,f c] (by
        intro t m
        simp at m
        rcases m with rfl|rfl|rfl <;> exact ge _)
      change _ ≤ degreeAt E x at h
      simp only [List.length_cons,List.length_nil,Nat.one_mul] at h3
      omega
    have d := sum_const_lower (degreeAt E) 3 L minThree
    rw [degree_sum ln E (fun e em =>
      ⟨(member _).mpr (edge_inside_mem.mp em).2.1,(member _).mpr (edge_inside_mem.mp em).2.2⟩)] at d
    change ell≤L.length at large
    omega

#print axioms large_block_dense_if_few_high_or_no_low
end LowerPath
end LongCyclePartite