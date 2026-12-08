import LowerBlockCost

namespace LongCyclePartite
namespace LowerPath
variable {k n ell : Nat}

theorem union_blocks_edge_budget
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    {A B : Vertex k n → Prop}
    (maxA : MaximalRobust G.adj A) (maxB : MaximalRobust G.adj B)
    (hasA : HasThree A) (hasB : HasThree B)
    (sa : (insideList vs A).length < ell) (sb : (insideList vs B).length < ell)
    (uniqueOverlap : ∀ {u v}, A u → B u → A v → B v → u=v) :
    vs.length+(insideList vs A).length+(insideList vs B).length ≤ es.length+8 := by
  classical
  let L := insideList vs A
  let J := insideList vs B
  let M := insideList vs (fun z => B z ∧ ¬A z)
  let W := L++M
  let E := edgeInsideList es A
  let F := edgeInsideList es B
  have wn : W.Nodup := by
    refine EdgeLists.append_nd (inside_nd vn A) (inside_nd vn _) ?_
    intro x hx y hy e
    subst y
    exact (inside_mem.mp hy).2.2 (inside_mem.mp hx).2
  have wne : W≠[] := by
    obtain ⟨a,_,_,aa,_⟩ := hasA
    have mem : a∈W := List.mem_append_left _ (inside_mem.mpr ⟨all a,aa⟩)
    exact fun h => by rw [h] at mem; cases mem
  have lenM : M.length ≤ J.length := EdgeLists.subLength (inside_nd vn _) (inside_nd vn _)
    (fun {x} hm => inside_mem.mpr ⟨(inside_mem.mp hm).1,(inside_mem.mp hm).2.1⟩)
  have ws : ∀ z∈W, z∈vs := fun z _ => all z
  have en : (E++F).Nodup := by
    refine EdgeLists.append_nd (edge_inside_nd exactE.1 _) (edge_inside_nd exactE.1 _) ?_
    intro x hx y hy eq
    subst y
    obtain ⟨mem,ax,ay⟩ := edge_inside_mem.mp hx
    obtain ⟨_,bx,by'⟩ := edge_inside_mem.mp hy
    have edge : G.adj x.1 x.2 := (exactE.2.2 _ _).mpr (Or.inl (by cases x; exact mem))
    exact G.partite edge (congrArg Prod.fst (uniqueOverlap ax bx ay by'))
  have sub : ∀ e∈E++F, e∈es := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact (edge_inside_mem.mp h).1
    · exact (edge_inside_mem.mp h).1
  have inW : ∀ u, A u ∨ B u → u∈W := by
    intro u hu
    by_cases au : A u
    · exact List.mem_append_left _ (inside_mem.mpr ⟨all u,au⟩)
    · exact List.mem_append_right _ (inside_mem.mpr ⟨all u,hu.resolve_left au,au⟩)
  have ends : ∀ e∈E++F, e.1∈W ∧ e.2∈W := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact ⟨inW _ (Or.inl (edge_inside_mem.mp h).2.1),inW _ (Or.inl (edge_inside_mem.mp h).2.2)⟩
    · exact ⟨inW _ (Or.inr (edge_inside_mem.mp h).2.1),inW _ (Or.inr (edge_inside_mem.mp h).2.2)⟩
  have conn : ∀ u v, u∈vs → v∈vs → WalkOn G.adj (fun x => x∈vs) u v :=
    fun u v _ _ => walk_mono (host_connectivity hk hn sat u v) (fun x _ => all x)
  have complete : ∀ u v, G.adj u v → (u,v)∈es ∨ (v,u)∈es :=
    fun _ _ h => (exactE.2.2 _ _).mp h
  have rank := finite_rank_monotone vn exactE.1 conn complete wne wn en ws sub ends
  have lowA : 2*(L.length-2)≤E.length := small_block_edge_cost G sat vn all exactE maxA hasA sa
  have lowB : 2*(J.length-2)≤F.length := small_block_edge_cost G sat vn all exactE maxB hasB sb
  change vs.length+L.length+J.length ≤ es.length+8
  change W.length+es.length ≥ vs.length+(E++F).length at rank
  simp only [W,List.length_append] at rank
  omega

theorem edge_away_from {V : Type} {R : V→V→Prop} {A : V→Prop}
    (rob : Robust R A) (has : HasThree A) {p : V} :
    ∃ x y, A x ∧ A y ∧ x≠p ∧ y≠p ∧ R x y := by
  obtain ⟨x,z,ax,az,xp,zp,xz⟩ := two_other_points has p
  obtain ⟨y,e,ay,yp⟩ := first_edge_of_walk (rob p x z ax az xp.symm zp.symm) xz
  exact ⟨x,y,ax,ay,xp.symm,yp,e⟩

theorem different_parts_from_away_edges (G : HostSubgraph k n)
    {A B : Vertex k n → Prop} (ra : Robust G.adj A) (rb : Robust G.adj B)
    (ha : HasThree A) (hb : HasThree B) {a b : Vertex k n} :
    ∃ x y, A x ∧ B y ∧ x≠a ∧ y≠b ∧ x.1≠y.1 := by
  obtain ⟨x,x',ax,ax',xa,x'a,ec⟩ := edge_away_from ra ha (p:=a)
  obtain ⟨y,y',by',_,yb,_,_⟩ := edge_away_from rb hb (p:=b)
  by_cases same : x.1=y.1
  · exact ⟨x',y,ax',by',x'a,yb,fun h => G.partite ec (same.trans h.symm)⟩
  · exact ⟨x,y,ax,by',xa,yb,same⟩

#print axioms union_blocks_edge_budget
#print axioms different_parts_from_away_edges
end LowerPath
end LongCyclePartite