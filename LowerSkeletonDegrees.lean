import LowerSkeleton

namespace LongCyclePartite
namespace LowerPath

namespace Skeleton
variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

def simpleEdges (Q : Skeleton G A vs es) : List (CoreV k n×CoreV k n) :=
  Q.simple.map (endsKey ∘ Q.get)
def extraEdges (Q : Skeleton G A vs es) : List (CoreV k n×CoreV k n) :=
  Q.extra.map (endsKey ∘ Q.get)

theorem simple_oriented (Q : Skeleton G A vs es) (x y : CoreV k n)
    (a : (x,y)∈Q.simpleEdges) : (y,x)∉Q.simpleEdges := by
  intro b
  exact key_rep_no_reverse (fun t m => localThread_distinct (Q.sound t (Q.simpleSub t m))) a b

theorem simple_support (Q : Skeleton G A vs es) (all : ∀ x, x∈vs) :
    ∀ e∈Q.simpleEdges, e.1∈highListOf G A vs ∧ e.2∈highListOf G A vs := by
  intro e m
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp m
  have t := Q.sound j (Q.simpleSub j jm)
  have h := localThread_high t
  have ed := localThread_near (fun ex => ⟨G.symmetric ex.1,ex.2.2,ex.2.1⟩) t
  have a := mem_high_list.mpr ⟨all _,ed.1.2.1,h.1⟩
  have b := mem_high_list.mpr ⟨all _,ed.2.2.1,h.2⟩
  rcases endsKey_ends (Q.get j) with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨x ▸ a,y ▸ b⟩
  · exact ⟨y ▸ b,x ▸ a⟩

theorem extra_support (Q : Skeleton G A vs es) (all : ∀ x, x∈vs) :
    ∀ e∈Q.extraEdges, e.1∈highListOf G A vs ∧ e.2∈highListOf G A vs := by
  intro e m
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp m
  have t := Q.sound j (Q.extraSub j jm)
  have h := localThread_high t
  have ed := localThread_near (fun ex => ⟨G.symmetric ex.1,ex.2.2,ex.2.1⟩) t
  have a := mem_high_list.mpr ⟨all _,ed.1.2.1,h.1⟩
  have b := mem_high_list.mpr ⟨all _,ed.2.2.1,h.2⟩
  rcases endsKey_ends (Q.get j) with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨x ▸ a,y ▸ b⟩
  · exact ⟨y ▸ b,x ▸ a⟩

theorem simple_not_loop (Q : Skeleton G A vs es) : ∀ e∈Q.simpleEdges, e.1≠e.2 := by
  rintro ⟨x,y⟩ em e
  have p := (Q.simpleAdj x y).mpr (Or.inl em)
  exact p.2.2.1 e

theorem simple_min_two (Q : Skeleton G A vs es)
    {ell : Nat} (sat : saturated G ell) (el : 5≤ell)
    (bm : MaximalRobust G.adj A) (vn : vs.Nodup)
    (size : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) :
    ∀ x∈highListOf G A vs, 2≤degreeAt Q.simpleEdges x := by
  intro x xm
  let X := highListOf G A vs
  change 5≤X.length at five
  have xn : X.Nodup := (inside_nd vn _).filter _
  obtain ⟨a,b,ea,eb,ab⟩ := actual_contracted_min_two sat el bm (inside_nd vn A)
    (fun _ m => (inside_mem.mp m).2) size xn (fun _ m => (mem_high_list.mp m).2) (by omega)
    (mem_high_list.mp xm).2
  rw [degree_eq_neighborsIn Q.simple_not_loop]
  exact two_members_length (neighborsIn_nodup Q.simpleNd Q.simple_oriented x)
    (mem_neighborsIn.mpr ((Q.simpleAdj _ _).mp ea))
    (mem_neighborsIn.mpr ((Q.simpleAdj _ _).mp eb)) ab

theorem high_min_three {G : HostSubgraph k n}
    (bm : MaximalRobust G.adj A) (vn : vs.Nodup)
    (size : 5≤(insideList vs A).length) (exactE : ExactEdges G es) :
    ∀ x∈highListOf G A vs, 3≤degreeAt (edgeInsideList es A) x := by
  intro x xm
  let E := edgeInsideList es A
  have irr : ∀ {a b}, G.adj a b → a≠b := fun h e => G.partite h (congrArg Prod.fst e)
  have xo := (mem_high_list.mp xm).2
  rcases actual_block_degree_split bm.1 irr (inside_nd vn A)
    (fun _ m => (inside_mem.mp m).2) (by omega) xo.1 with h|h
  · exact False.elim (xo.2 h)
  obtain ⟨a,b,c,ea,eb,ec,ab,ac,bc⟩ := h
  have m : ∀ {v}, Induced G.adj A x v → v∈neighborsIn E x :=
    fun e => mem_neighborsIn.mpr ((induced_edges_complete exactE A _ _).mp e)
  have H := three_members_length
    (neighborsIn_nodup (edge_inside_nd exactE.1 A)
      (fun p q em rm => exactE.2.1 p q (edge_inside_mem.mp em).1
        (edge_inside_mem.mp rm).1) x)
    (m ea) (m eb) (m ec) ab ac bc
  change 3≤degreeAt E x
  rw [degree_eq_neighborsIn]
  · exact H
  · intro e em ze
    obtain ⟨a,b⟩ := e
    exact irr ((exactE.2.2 a b).mpr (Or.inl (edge_inside_mem.mp em).1)) ze

def OnlyBadExcluded (Q : Skeleton G A vs es) : Prop :=
  ∀ z w, (z,w)∈doubleEdges G A es → let d := Q.get (.double (z,w))
    ¬(degreeAt Q.simpleEdges d.a=2 ∧ degreeAt Q.extraEdges d.a=1 ∧
        degreeAt Q.simpleEdges d.b=2 ∧ degreeAt Q.extraEdges d.b=1)

end Skeleton

section Charge
variable {J V : Type} [BEq V] [LawfulBEq V]

theorem countCharges_filter (tickets : List J) (assign : J → V) (x : V) :
    countCharges tickets assign x = (tickets.filter (fun j => x==assign j)).length := by
  induction tickets with
  | nil => rfl
  | cons a t ih =>
    cases e : x==assign a <;> simp [countCharges,hit,e,Nat.add_comm] at ih ⊢ <;> omega

theorem degreeAt_filter_edges (l : List J) (f : J → V×V) (x : V)
    (h : ∀ t∈l,(f t).1≠(f t).2) :
    degreeAt (l.map f) x=(l.filter (fun j => x==(f j).1 || x==(f j).2)).length := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    have ne := h t (by simp)
    have rec := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change hit x (f t).1+hit x (f t).2+degreeAt (ts.map f) x =
      ((t::ts).filter (fun j => x==(f j).1 || x==(f j).2)).length
    by_cases a : (x==(f t).1)=true <;> by_cases b : (x==(f t).2)=true
    · exact False.elim (ne ((beq_iff_eq.mp a).symm.trans (beq_iff_eq.mp b)))
    · have bf : (x==(f t).2)=false := Bool.eq_false_iff.mpr b
      simp [hit,a,bf,rec,Nat.add_comm]
    · have af : (x==(f t).1)=false := Bool.eq_false_iff.mpr a
      simp [hit,af,b,rec,Nat.add_comm]
    · have af : (x==(f t).1)=false := Bool.eq_false_iff.mpr a
      have bf : (x==(f t).2)=false := Bool.eq_false_iff.mpr b
      simp [hit,af,bf,rec]

theorem inject_assigned_to_incident {K : Type} [BEq K] [LawfulBEq K] {tickets : List J} (tn : tickets.Nodup)
    (assign : J → V) (mark : J → K) (inj : ∀ {a b}, mark a=mark b → a=b)
    (extra : List K) (f : K → V×V) (x : V)
    (nr : ∀ j∈extra, (f j).1≠(f j).2)
    (loc : ∀ t∈tickets, assign t=x → mark t∈extra ∧ (x=(f (mark t)).1 ∨ x=(f (mark t)).2)) :
    countCharges tickets assign x ≤ degreeAt (extra.map f) x := by
  rw [countCharges_filter,degreeAt_filter_edges extra f x nr]
  let S := tickets.filter (fun j => x==assign j)
  let F := extra.filter (fun j => x==(f j).1 || x==(f j).2)
  have nd : (S.map mark).Nodup := EdgeLists.map_nd mark @inj (tn.filter _)
  have sub : ∀ {y}, y∈S.map mark → y∈F := by
    intro y ym
    obtain ⟨t,tm,rfl⟩ := List.mem_map.mp ym
    obtain ⟨m,e⟩ := List.mem_filter.mp tm
    obtain ⟨te,hit⟩ := loc t m (beq_iff_eq.mp e).symm
    exact List.mem_filter.mpr ⟨te,by simpa using hit⟩
  simpa [S,F] using sub_length_left_nodup nd @sub

end Charge

#print axioms Skeleton.simple_min_two
#print axioms Skeleton.high_min_three
#print axioms inject_assigned_to_incident
end LowerPath
end LongCyclePartite