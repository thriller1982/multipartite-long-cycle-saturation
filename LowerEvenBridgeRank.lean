import LowerEvenColors

namespace LongCyclePartite
namespace LowerPath

private theorem walk_rewrite_edges {V : Type} {R S : V → V → Prop}
    (lift : ∀ {a b}, R a b → WalkOn S (fun _ => True) a b)
    {a b : V} (h : WalkOn R (fun _ => True) a b) :
    WalkOn S (fun _ => True) a b := by
  obtain ⟨p,c,f,l,aL⟩ := h
  induction p generalizing a with
  | nil => cases f
  | cons u t ih =>
    have e : u=a := Option.some.inj f
    subst u
    cases t with
    | nil =>
      have e : a=b := Option.some.inj l
      subst b
      exact walk_refl trivial
    | cons v t =>
      exact walk_trans (lift c.1) (ih c.2 rfl (by simpa using l) (fun _ _ => trivial))

private theorem preserve_cut_connectivity {V : Type} {R : V → V → Prop} {u v : V}
    (sym : ∀ {a b}, R a b → R b a) (detour : WalkOn (CutEdge R u v) (fun _ => True) u v)
    {a b : V} (walk : WalkOn R (fun _ => True) a b) :
    WalkOn (CutEdge R u v) (fun _ => True) a b := by
  classical
  apply walk_rewrite_edges _ walk
  intro a b e
  by_cases f : a=u ∧ b=v
  · rcases f with ⟨rfl,rfl⟩
    exact detour
  by_cases g : a=v ∧ b=u
  · rcases g with ⟨rfl,rfl⟩
    exact walk_symm (fun e => cut_symm @sym e) detour
  exact ⟨[a,b],⟨⟨e,f,g⟩,trivial⟩,rfl,rfl,fun _ _ => trivial⟩

theorem equal_rank_external_edges_are_bridges {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (has : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (same : vs.length+(edgeInsideList es A).length=(insideList vs A).length+es.length)
    {u v : CoreV k n} (uv : G.adj u v) (out : ¬(A u ∧ A v)) :
    Bridge G.adj u v := by
  refine ⟨uv,?_⟩
  intro detour
  let L := insideList vs A
  let E := edgeInsideList es A
  obtain ⟨w,_,_,wm,_⟩ := has
  have ne : L≠[] := by
    intro h
    have mem : w∈L := inside_mem.mpr ⟨all w,wm⟩
    rw [h] at mem
    cases mem
  have ec : ∃ t∈es,(t=(u,v) ∨ t=(v,u)) := by
    rcases (exactE.2.2 _ _).mp uv with h|h
    · exact ⟨(u,v),h,Or.inl rfl⟩
    · exact ⟨(v,u),h,Or.inr rfl⟩
  obtain ⟨t,tm,tv⟩ := ec
  let Cut := CutEdge G.adj u v
  let ES := es.erase t
  have nd : ES.Nodup := exactE.1.erase t
  have conn : ∀ a b, a∈vs → b∈vs → WalkOn Cut (fun x => x∈vs) a b :=
    fun a b _ _ => walk_mono (preserve_cut_connectivity G.symmetric detour
      (host_connectivity hk hn sat a b)) (fun x _ => all x)
  have ex : ∀ a b, Cut a b → (a,b)∈ES ∨ (b,a)∈ES := by
    intro a b edge
    have l : (a,b)≠t := by
      intro q
      rcases tv with f|f
      · have r := q.trans f
        exact edge.2.1 ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩
      · have r := q.trans f
        exact edge.2.2 ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩
    have r : (b,a)≠t := by
      intro q
      rcases tv with f|f
      · have r := q.trans f
        exact edge.2.2 ⟨congrArg Prod.snd r,congrArg Prod.fst r⟩
      · have r := q.trans f
        exact edge.2.1 ⟨congrArg Prod.snd r,congrArg Prod.fst r⟩
    rcases (exactE.2.2 _ _).mp edge.1 with h|h
    · exact Or.inl ((List.mem_erase_of_ne l).mpr h)
    · exact Or.inr ((List.mem_erase_of_ne r).mpr h)
  have retained : ∀ e∈E, e∈ES := by
    intro e em
    obtain ⟨orig,ea,eb⟩ := edge_inside_mem.mp em
    have q : e≠t := by
      intro f
      subst e
      rcases tv with rfl|rfl
      · exact out ⟨ea,eb⟩
      · exact out ⟨eb,ea⟩
    exact (List.mem_erase_of_ne q).mpr orig
  have m := finite_rank_monotone vn nd conn ex ne (inside_nd vn A)
    (edge_inside_nd exactE.1 A) (fun _ _ => all _) retained
    (fun e h => ⟨inside_mem.mpr ⟨all _,(edge_inside_mem.mp h).2.1⟩,
      inside_mem.mpr ⟨all _,(edge_inside_mem.mp h).2.2⟩⟩)
  have esn : ES.length=es.length-1 := List.length_erase_of_mem tm
  have enough : 0<es.length := by
    have ge := sub_length_left_nodup (by simp : ([t] : List (CoreV k n×CoreV k n)).Nodup)
      (fun {x} ix => (List.mem_singleton.mp ix).symm ▸ tm)
    simp at ge
    omega
  change vs.length+E.length=L.length+es.length at same
  change L.length+ES.length ≥ vs.length+E.length at m
  omega

#print axioms equal_rank_external_edges_are_bridges
end LowerPath
end LongCyclePartite