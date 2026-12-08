import LowerConnector

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

def HasThree (A : V → Prop) : Prop :=
  ∃ x y z, A x ∧ A y ∧ A z ∧ x≠y ∧ x≠z ∧ y≠z

def InCyclicBlock (R : V → V → Prop) (x : V) : Prop :=
  ∃ A, MaximalRobust R A ∧ HasThree A ∧ A x

theorem noCyclic_bridge [BEq V] [LawfulBEq V]
    {vs : List V} (nd : vs.Nodup) (all : ∀ x, x∈vs)
    (sym : ∀ {a b}, R a b → R b a) (ir : ∀ {a b}, R a b → a≠b)
    {x y : V} (e : R x y) (ny : ¬InCyclicBlock R y) : Bridge R x y := by
  apply Classical.byContradiction
  intro b
  obtain ⟨A,m,ax,ay,z,az,zx,zy⟩ :=
    nonbridge_has_maximal_block (R:=R) nd all (fun e => sym e) e (ir e) b
  exact ny ⟨A,m,⟨x,y,z,ax,ay,az,ir e,zx.symm,zy.symm⟩,ay⟩

theorem bridge_symm {x y : V} (sym : ∀ {a b}, R a b → R b a)
    (b : Bridge R x y) : Bridge R y x := by
  refine ⟨sym b.1,?_⟩
  intro w
  obtain ⟨p,c,s,t,all⟩ := walk_symm (cut_symm sym) w
  exact b.2 ⟨p,chain_mono (fun e => cut_comm.mp e) p c,s,t,all⟩

theorem bridge_prefix [BEq V] [LawfulBEq V]
    {vs : List V} (nd : vs.Nodup) (all : ∀ x, x∈vs)
    (sym : ∀ {a b}, R a b → R b a) (ir : ∀ {a b}, R a b → a≠b)
    (p : List V) (z : V) (ch : chain R (p++[z]))
    (nc : ∀ x∈p, ¬InCyclicBlock R x) : chain (Bridge R) (p++[z]) := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    cases p with
    | nil =>
      exact ⟨bridge_symm (fun e => sym e)
        (noCyclic_bridge (R:=R) nd all (fun e => sym e) ir (sym ch.1) (nc a (by simp))),trivial⟩
    | cons b r =>
      exact ⟨noCyclic_bridge (R:=R) nd all (fun e => sym e) ir ch.1 (nc b (by simp)),
        ih ch.2 (fun x hx => nc x (List.mem_cons_of_mem _ hx))⟩

theorem no_return_after_exit {ok : V → Prop} (sym : ∀ {u v}, R u v → R v u)
    (max : MaximalRobust R ok)
    {p l r : List V} {x a : V} (eq : p=l++x::r) (no : ¬ok x)
    (nd : p.Nodup) (ch : chain R p) (hs : p.head? = some a) (ao : ok a) :
    ∀ z∈x::r, ¬ok z := by
  intro z zm zo
  rcases List.mem_cons.mp zm with rfl|rm
  · exact no zo
  · obtain ⟨q,t,rr⟩ := List.append_of_mem rm
    let pref := l++x::(q++[z])
    have f : p = pref++t := by simp [eq,rr,pref,List.append_assoc]
    have np := (List.pairwise_append.mp (f ▸ nd)).1
    have cp := chain_left _ _ (f ▸ ch)
    have hp : pref.head?=some a := by cases l <;> simpa [eq,pref] using hs
    have ep : pref.getLast?=some z := by
      have e : pref = (l++x::q)++[z] := by simp [pref,List.append_assoc]
      rw [e,List.getLast?_append]; rfl
    have ip := maximal_robust_contains_path sym max np cp hp ep ao zo
    exact no (ip x (by simp [pref]))

theorem one_or_two_bridge_connector {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell) (large : 5≤ell)
    {vs : List (Vertex k n)} (nd : vs.Nodup) (all : ∀ x, x∈vs)
    {A : Vertex k n → Prop} (am : MaximalRobust G.adj A) (at' : HasThree A)
    (apart :
      ∀ P Q, MaximalRobust G.adj P → MaximalRobust G.adj Q →
        HasThree P → HasThree Q → (∃ x, P x ∧ Q x) → ∀ x, P x ↔ Q x)
    {p : List (Vertex k n)} {a b : Vertex k n} (pn : p.Nodup) (pc : chain G.adj p)
    (ph : p.head? = some a) (pe : p.getLast? = some b)
    (aa : A a) (nb : ¬A b) (bc : InCyclicBlock G.adj b) :
    ∃ B, MaximalRobust G.adj B ∧ HasThree B ∧
      (∀ x, A x → ¬B x) ∧
      ∃ (s t : Vertex k n), A s ∧ B t ∧
        (Bridge G.adj s t ∨ ∃ c, ¬A c ∧ ¬B c ∧ Bridge G.adj s c ∧ Bridge G.adj c t) := by
  obtain ⟨l,r₀,x,pEq,nx,lA⟩ := split_first_bad A ⟨b,getLast_mem pe,nb⟩
  have ln : l≠[] := by
    intro e
    have xA : x=a := Option.some.inj (by simpa [pEq,e] using ph)
    exact nx (xA ▸ aa)
  obtain ⟨s0,sl⟩ := some_last_of_nonempty ln
  have sa : A s0 := lA s0 (getLast_mem sl)
  have tail : (x::r₀).getLast? = some b := by
    have h := pe
    rw [pEq,List.getLast?_append] at h
    cases t : (x::r₀).getLast? with
    | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp t))
    | some z => simpa [t] using h
  obtain ⟨m,r,y,rEq,cy,mn⟩ := split_first_bad (fun u => ¬InCyclicBlock G.adj u)
    ⟨b,getLast_mem tail,fun h => h bc⟩
  have yc : InCyclicBlock G.adj y := Classical.byContradiction cy
  have yy : y∈x::r₀ := rEq.symm ▸ (List.mem_append_right _ (List.mem_cons_self _ _))
  have ya : ¬A y := no_return_after_exit G.symmetric am pEq nx pn pc ph aa y yy
  obtain ⟨B,bm,bt,yb⟩ := yc
  have disj : ∀ z, A z → ¬B z := by
    intro z za zb
    exact ya ((apart A B am bm at' bt ⟨z,za,zb⟩ y).mpr yb)
  obtain ⟨L,lEq⟩ := List.getLast?_eq_some_iff.mp sl
  let Q := s0::(m++[y])
  have full : p=L++(Q++r) := by rw [pEq,rEq,lEq]; simp [Q,List.append_assoc]
  have cq := chain_left Q r (chain_right L _ (full ▸ pc))
  have nq := (List.pairwise_append.mp (List.pairwise_append.mp (full ▸ pn)).2.1).1
  refine ⟨B,bm,bt,disj,s0,y,sa,yb,?_⟩
  cases m with
  | nil =>
    have e : G.adj s0 y := cq.1
    have ne : s0≠y := fun e => G.partite cq.1 (congrArg Prod.fst e)
    apply Or.inl
    apply Classical.byContradiction
    intro no
    obtain ⟨D,dm,ds,dy,q,dq,qs,qy⟩ :=
      nonbridge_has_maximal_block (R:=G.adj) nd all (fun e => G.symmetric e) e ne no
    have dt : HasThree D := ⟨s0,y,q,ds,dy,dq,ne,qs.symm,qy.symm⟩
    exact ya ((apart A D am dm at' dt ⟨s0,sa,ds⟩ y).mpr dy)
  | cons t m =>
    have hr : chain (Bridge G.adj) (t::(m++[y])) :=
      bridge_prefix nd all G.symmetric (fun e he => G.partite e (congrArg Prod.fst he))
        (t::m) y cq.2 mn
    have br : Bridge G.adj s0 t := noCyclic_bridge (R:=G.adj) nd all
      (fun e => G.symmetric e) (fun e he => G.partite e (congrArg Prod.fst he))
      cq.1 (mn t (by simp))
    cases m with
    | nil =>
      exact Or.inr ⟨t,fun ha => mn t (by simp) ⟨A,am,at',ha⟩,
        fun hb => mn t (by simp) ⟨B,bm,bt,hb⟩,br,hr.1⟩
    | cons u m =>
      have ff : (s0::t::u::(m++[y])).Nodup := nq
      have ch : chain (Bridge G.adj) (s0::t::u::(m++[y])) := ⟨br,hr⟩
      cases m with
      | nil =>
        exact False.elim (three_bridges_impossible G sat large ff ch.1 ch.2.1 ch.2.2.1)
      | cons v m =>
        have nf : ([s0,t,u,v] : List (Vertex k n)).Nodup :=
          ff.sublist (List.sublist_append_left [s0,t,u,v] (m++[y]))
        exact False.elim (three_bridges_impossible G sat large nf ch.1 ch.2.1 ch.2.2.1)

#print axioms one_or_two_bridge_connector
end LowerPath
end LongCyclePartite