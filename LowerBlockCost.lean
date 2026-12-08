import LowerConnectorExist

namespace LongCyclePartite
namespace LowerPath

variable {V : Type}

theorem two_other_points {P : V → Prop} (ht : HasThree P) (x : V) :
    ∃ a b, P a ∧ P b ∧ x≠a ∧ x≠b ∧ a≠b := by
  obtain ⟨a,b,c,pa,pb,pc,ab,ac,bc⟩ := ht
  by_cases xa : x=a
  · exact ⟨b,c,pb,pc,fun e => ab (xa.symm.trans e),fun e => ac (xa.symm.trans e),bc⟩
  · by_cases xb : x=b
    · exact ⟨a,c,pa,pc,xa,fun e => bc (xb.symm.trans e),ac⟩
    · exact ⟨a,b,pa,pb,xa,xb,ab⟩

noncomputable def edgeInsideList (es : List (V × V)) (P : V → Prop) : List (V × V) := by
  classical
  exact es.filter (fun e => decide (P e.1 ∧ P e.2))

theorem edge_inside_mem {es : List (V×V)} {P : V → Prop} {e : V×V} :
    e∈edgeInsideList es P ↔ e∈es ∧ P e.1 ∧ P e.2 := by
  classical
  simp [edgeInsideList]

theorem edge_inside_nd {es : List (V×V)} (nd : es.Nodup) (P : V → Prop) :
    (edgeInsideList es P).Nodup := by
  classical
  exact nd.filter _

theorem three_members_length [BEq V] [LawfulBEq V]
    {l : List V} (nd : l.Nodup)
    {a b c : V} (am : a∈l) (bm : b∈l) (cm : c∈l) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    3≤l.length := by
  have n3 : ([a,b,c] : List V).Nodup := by simp [ab,ac,bc]
  have sub : ∀ {z}, z∈([a,b,c] : List V) → z∈l := by
    intro z h
    simp at h
    rcases h with rfl|rfl|rfl
    · exact am
    · exact bm
    · exact cm
  exact EdgeLists.subLength n3 nd @sub

theorem block_min_two_edges {k n : Nat} {G : HostSubgraph k n}
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    {A : Vertex k n → Prop} (rob : Robust G.adj A) (has : HasThree A) :
    2 ≤ (edgeInsideList es A).length := by
  obtain ⟨u,i,j,au,ai,aj,ui,uj,ij⟩ := has
  obtain ⟨x,y,xi,yi,ex,ey,xy⟩ :=
    at_least_two_neighbors rob (fun e h => G.partite e (congrArg Prod.fst h))
      au ai aj ui uj ij
  have xU : x≠u := fun h => G.partite ex (congrArg Prod.fst h.symm)
  have yU : y≠u := fun h => G.partite ey (congrArg Prod.fst h.symm)
  rcases (exactE.2.2 _ _).mp ex with e|e <;> rcases (exactE.2.2 _ _).mp ey with f|f
  · exact two_members_length (edge_inside_nd exactE.1 _)
      (edge_inside_mem.mpr ⟨e,au,xi⟩) (edge_inside_mem.mpr ⟨f,au,yi⟩)
      (fun h => xy (congrArg Prod.snd h))
  · exact two_members_length (edge_inside_nd exactE.1 _)
      (edge_inside_mem.mpr ⟨e,au,xi⟩) (edge_inside_mem.mpr ⟨f,yi,au⟩)
      (fun h => yU (congrArg Prod.fst h).symm)
  · exact two_members_length (edge_inside_nd exactE.1 _)
      (edge_inside_mem.mpr ⟨e,xi,au⟩) (edge_inside_mem.mpr ⟨f,au,yi⟩)
      (fun h => xU (congrArg Prod.fst h))
  · exact two_members_length (edge_inside_nd exactE.1 _)
      (edge_inside_mem.mpr ⟨e,xi,au⟩) (edge_inside_mem.mpr ⟨f,yi,au⟩)
      (fun h => xy (congrArg Prod.fst h))

theorem small_block_edge_cost {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    {A : Vertex k n → Prop} (max : MaximalRobust G.adj A) (has : HasThree A)
    (small : (insideList vs A).length < ell) :
    2*((insideList vs A).length-2) ≤ (edgeInsideList es A).length := by
  by_cases four : 4≤(insideList vs A).length
  · apply complete_part_cost (inside_nd vn _) (edge_inside_nd exactE.1 _) four Prod.fst
    · intro u hm
      have ui := (inside_mem.mp hm).2
      obtain ⟨a,b,ai,bi,ua,ub,ab⟩ := two_other_points has u
      obtain ⟨x,y,xi,yi,ex,ey,xy⟩ :=
        at_least_two_neighbors max.1 (fun e h => G.partite e (congrArg Prod.fst h))
          ui ai bi ua ub ab
      exact ⟨x,inside_mem.mpr ⟨all x,xi⟩,y,inside_mem.mpr ⟨all y,yi⟩,xy,G.partite ex,G.partite ey⟩
    · intro a ha b hb ne
      have ai := (inside_mem.mp ha).2
      have bi := (inside_mem.mp hb).2
      have ad := small_block_complete G sat max (inside_nd vn A)
        (fun x xi => inside_mem.mpr ⟨all x,xi⟩) small ai bi ne
      rcases (exactE.2.2 _ _).mp ad with e|e
      · exact Or.inl (edge_inside_mem.mpr ⟨e,ai,bi⟩)
      · exact Or.inr (edge_inside_mem.mpr ⟨e,bi,ai⟩)
  · have h := block_min_two_edges exactE max.1 has
    omega

theorem block_cost_lifts {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    {A : Vertex k n → Prop} (max : MaximalRobust G.adj A) (has : HasThree A)
    (small : (insideList vs A).length < ell) :
    vs.length + (insideList vs A).length ≤ es.length+4 := by
  let L := insideList vs A
  let E := edgeInsideList es A
  have ne : L≠[] := by
    obtain ⟨a,_,_,aa,_⟩ := has
    exact fun h => by have mm : a∈L := inside_mem.mpr ⟨all a,aa⟩; rw [h] at mm; cases mm
  have connected : ∀ a b, a∈vs → b∈vs → WalkOn G.adj (fun x => x∈vs) a b :=
    fun a b _ _ => walk_mono (host_connectivity hk hn sat a b) (fun x _ => all x)
  have cond : ∀ a b, G.adj a b → (a,b)∈es ∨ (b,a)∈es := fun _ _ e => (exactE.2.2 _ _).mp e
  have base := finite_rank_monotone vn exactE.1 connected cond ne (inside_nd vn A)
    (edge_inside_nd exactE.1 A) (fun x _ => all x) (fun e h => (edge_inside_mem.mp h).1)
    (fun e h => ⟨inside_mem.mpr ⟨all _,(edge_inside_mem.mp h).2.1⟩,
      inside_mem.mpr ⟨all _,(edge_inside_mem.mp h).2.2⟩⟩)
  change L.length+es.length ≥ vs.length+E.length at base
  have low : 2*(L.length-2)≤E.length := small_block_edge_cost G sat vn all exactE max has small
  change vs.length+L.length≤es.length+4
  omega

theorem bridge_contact_big {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (hk : 2≤k) (hn : 0<n)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    {es : List (Vertex k n × Vertex k n)} (exactE : ExactEdges G es)
    {A : Vertex k n → Prop} (max : MaximalRobust G.adj A) (has : HasThree A)
    {h a : Vertex k n} (outside : ¬A h) (inside : A a) (edge : Bridge G.adj h a)
    (budget : es.length+5 < vs.length+ell) (large : 4≤ell) :
    ell≤(insideList vs A).length := by
  apply Classical.byContradiction
  intro small
  have sm : (insideList vs A).length < ell := by omega
  have bd := block_cost_lifts G sat hk hn vn all exactE max has sm
  obtain ⟨x,y,xi,yi,ax,ay,xy⟩ := two_other_points has a
  have bg := contact_block_size G sat max (inside_nd vn A)
    (fun x hx => inside_mem.mpr ⟨all x,hx⟩) outside inside edge xi yi ax.symm ay.symm xy large
  omega

#print axioms small_block_edge_cost
#print axioms block_cost_lifts
#print axioms bridge_contact_big
end LowerPath
end LongCyclePartite