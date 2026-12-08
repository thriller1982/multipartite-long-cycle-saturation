import TwinCoreSupport

namespace LongCyclePartite.TwinTransfer.ResidueGap
open LowerPath (Induced chain_induced alternating_cycle_projection mem_first)

structure GapPaths {r s : Nat} (D : Base r s) : Prop where
  forbids : ¬longCycle (oldAdj D) (r-1)
  edge_edge : ∀ i j, i≠j → ∃ x y, on D i x ∧ on D j y ∧
    longPath (omitTwo D i j) (r-2) x y
  old_edge_near : ∀ (i : Fin s) (x : Fin r), on D i x →
    ∃ y, on D i y ∧ longPath (omitOne D i) (r-2) x y
  old_edge_far : ∀ (i : Fin s) (x : Fin r), ¬on D i x →
    ∃ y, on D i y ∧ longPath (omitOne D i) (r-1) x y

variable {r s : Nat} (D : Base r s)

def flag : Point r s → Bool
  | .mid _ | .twin => false
  | _ => true

private theorem flip_flag {a b : Point r s} (e : adj D a b) : flag a≠flag b := by
  cases a <;> cases b <;> simp [adj] at e <;> simp [flag]

private def noRelay (x : Point r s) : Prop := x≠.relayOne ∧ x≠.relayTwo

def projectOld (x : Point r s) : Fin r :=
  match x with
  | .old u => u
  | _ => ⟨0,by have := D.fewOld; omega⟩

private theorem high_not_relay_is_old {x : Point r s} (h : flag x=true) (p : noRelay x) :
    x=.old (projectOld D x) := by
  cases x <;> simp_all [flag,noRelay,projectOld]

private def viaPoint (a b : Point r s) : Prop := ∃ x, adj D a x ∧ adj D x b

private theorem project_step {a b : Point r s} (e : viaPoint D a b)
    (ao : a=.old (projectOld D a)) (bo : b=.old (projectOld D b)) (ne : a≠b) :
    oldAdj D (projectOld D a) (projectOld D b) := by
  cases a <;> try cases ao
  cases b <;> try cases bo
  rename_i a b
  obtain ⟨m,am,mb⟩ := e
  have ab : a≠b := fun h => ne (congrArg Point.old h)
  have link {i : Fin s} (aa : on D i a) (bb : on D i b) : oldAdj D a b := by
    refine ⟨i,trivial,?_⟩
    rcases aa with a|a <;> rcases bb with b|b
    · exact False.elim (ab (a.trans b.symm))
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨a,b⟩
    · exact False.elim (ab (a.trans b.symm))
  cases m <;> simp [adj] at am mb
  · exact link am mb
  · exact link am mb

private theorem included_via_path {q : List (Point r s)}
    (c : chain (Induced (viaPoint D) noRelay) q)
    (begin : ∀ a, q.head?=some a → noRelay a) :
    ∀ x∈q, noRelay x := by
  induction q with
  | nil => simp
  | cons a t ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact begin _ rfl
    · cases t with
      | nil => cases m
      | cons b t =>
        apply ih c.2 _ x m
        intro z h
        have e : b=z := Option.some.inj h
        exact e ▸ c.1.2.2

private theorem project_chain {q : List (Point r s)}
    (nd : q.Nodup) (ch : chain (viaPoint D) q)
    (inside : ∀ x∈q, x=.old (projectOld D x)) :
    chain (oldAdj D) (q.map (projectOld D)) := by
  induction q with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      obtain ⟨no,nt⟩ := List.nodup_cons.mp nd
      exact ⟨project_step D ch.1 (inside a (by simp)) (inside b (by simp)) (fun e => no (by simp [e])),
        ih nt ch.2 (fun z m => inside z (List.mem_cons_of_mem _ m))⟩

private theorem distinct_ends {V : Type} {q : List V} {a b : V}
    (nd : q.Nodup) (h : q.head?=some a) (t : q.getLast?=some b) (sz : 2≤q.length) : a≠b := by
  intro eq
  subst b
  cases q with
  | nil => cases h
  | cons z r =>
    have e : z=a := Option.some.inj h
    subst z
    cases r with
    | nil => simp at sz
    | cons z r =>
      have t' : (z::r).getLast?=some a := by simpa using t
      exact (List.nodup_cons.mp nd).1 (getLast_mem t')

theorem gap_old_cycle_project {h : Nat} (min : 3≤h)
    (cyc : longCycle (adj D) (2*h)) : longCycle (oldAdj D) h := by
  obtain ⟨p,u,v,pn,cp,hp,tp,cl,ll,l3⟩ := cyc
  have avoid : ∀ x∈p, noRelay x := by
    intro x xm
    refine ⟨?_,?_⟩
    · intro e
      subst x
      obtain ⟨a,b,ea,eb,ne⟩ := cycle_vertices_two (adj_sym D) pn cp hp tp cl l3 _ xm
      exact ne ((relay_only_neighbor D (b:=false) ea).trans (relay_only_neighbor D (b:=false) eb).symm)
    · intro e
      subst x
      obtain ⟨a,b,ea,eb,ne⟩ := cycle_vertices_two (adj_sym D) pn cp hp tp cl l3 _ xm
      exact ne ((relay_only_neighbor D (b:=true) ea).trans (relay_only_neighbor D (b:=true) eb).symm)
  let R := Induced (adj D) noRelay
  let S := Induced (viaPoint D) noRelay
  have full : longCycle R (2*h) := ⟨p,u,v,pn,chain_induced p cp avoid,hp,tp,
    ⟨cl,avoid _ (getLast_mem tp),avoid _ (mem_first hp)⟩,ll,l3⟩
  have flip : ∀ {a b}, R a b → flag a≠flag b := fun e => flip_flag D e.1
  have step : ∀ {a b c}, R a b → R b c → flag a=true → S a c :=
    fun e f _ => ⟨⟨_,e.1,f.1⟩,e.2.1,f.2.2⟩
  obtain ⟨q,a,b,qn,qc,hq,tq,edge,lg,sz,flags⟩ :=
    alternating_cycle_projection flag @flip @step (by omega) full
  have noRel := included_via_path D qc (by
    intro x xq
    exact (Option.some.inj (hq.symm.trans xq)) ▸ edge.2.2)
  have inside : ∀ x∈q, x=.old (projectOld D x) := fun x m =>
    high_not_relay_is_old D (flags x m) (noRel x m)
  have nd : (q.map (projectOld D)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ qn
    intro x y xm ym ne eq
    exact ne ((inside x xm).trans ((congrArg Point.old eq).trans (inside y ym).symm))
  have ee := project_step D edge.1 (inside b (getLast_mem tq)) (inside a (mem_first hq))
    (distinct_ends qn hq tq (by omega)).symm
  exact ⟨q.map (projectOld D),projectOld D a,projectOld D b,nd,
    project_chain D qn (chain_mono (fun e => e.1) _ qc) inside,
    by simp [List.head?_map,hq],by simp [List.getLast?_map,tq],ee,by simp; omega,by simpa⟩

theorem gap_core_no_long (P : GapPaths D) : ¬longCycle (adj D) (2*r-2) := by
  intro c
  have h : 2*r-2=2*(r-1) := by have := D.fewOld; omega
  exact P.forbids (gap_old_cycle_project D (by have := D.fewOld; omega) (h ▸ c))

#print axioms gap_old_cycle_project
#print axioms gap_core_no_long
end LongCyclePartite.TwinTransfer.ResidueGap

