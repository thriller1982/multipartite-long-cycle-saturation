import Twin20Graph
import SubdivCycle
import PetersenNoHamilton

namespace LongCyclePartite.Twin20
open LowerPath

def highFlag (x : Fin 28) : Bool := decide (x.val<10 ∨ 26≤x.val)
def old (x : Fin 28) : Fin 10 := ⟨x.val%10,Nat.mod_lt _ (by decide)⟩
def ends (x : Fin 28) : Fin 10×Fin 10 :=
  ([(1,2),(2,3),(3,4),(4,0),(5,7),(6,8),(7,9),(8,5),
    (9,6),(0,5),(1,6),(2,7),(3,8),(4,9),(0,1),(0,1)] :
     List (Fin 10×Fin 10))[x.val-10]?.getD (0,0)

def oldInc (u v : Fin 28) : Prop :=
  u.val<10 → (old u=(ends v).1 ∨ old u=(ends v).2) ∧
    SparseTransfer.Petersen.adj (ends v).1 (ends v).2
instance (u v : Fin 28) : Decidable (oldInc u v) := by
  unfold oldInc SparseTransfer.Petersen.adj
  infer_instance

def edgeOk (u v : Fin 28) : Prop :=
  highFlag u≠highFlag v ∧
  (u=26 → v=11) ∧ (v=26 → u=11) ∧ (u=27 → v=24) ∧ (v=27 → u=24) ∧
  oldInc u v ∧ oldInc v u

instance (u v : Fin 28) : Decidable (edgeOk u v) := by unfold edgeOk; infer_instance

private theorem edgeOk_swap {u v : Fin 28} (e : edgeOk u v) : edgeOk v u := by
  obtain ⟨f,a,b,c,d,p,q⟩ := e
  exact ⟨f.symm,b,a,d,c,q,p⟩

private theorem edgeOk_adj {u v : Fin 28} (e : adj u v) : edgeOk u v := by
  have h : coreEdges.all (fun w => decide (edgeOk w.1 w.2)) = true := by decide
  rcases (complete u v).mp e with e|e
  · exact of_decide_eq_true (List.all_eq_true.mp h _ e)
  · exact edgeOk_swap (of_decide_eq_true (List.all_eq_true.mp h _ e))

def stepR (a b : Fin 28) : Prop := ∃ x, adj a x ∧ adj x b

private theorem old_adj_step {u v : Fin 28} (e : stepR u v)
    (hu : u.val<10) (hv : v.val<10) (ne : u≠v) : SparseTransfer.Petersen.adj (old u) (old v) := by
  obtain ⟨z,uz,zv⟩ := e
  obtain ⟨a,ae⟩ := (edgeOk_adj uz).2.2.2.2.2.1 hu
  obtain ⟨b,_⟩ := (edgeOk_adj zv).2.2.2.2.2.2 hv
  have val {x : Fin 28} (hx : x.val<10) : (old x).val=x.val := Nat.mod_eq_of_lt hx
  have distinct := fun h : old u=old v => ne (Fin.ext ((val hu).symm.trans ((congrArg Fin.val h).trans (val hv))))
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim (distinct (a.trans b.symm))
  · simpa [a,b] using ae
  · simpa [a,b] using SparseTransfer.Petersen.symm ae
  · exact False.elim (distinct (a.trans b.symm))

private theorem projected_chain {p : List (Fin 28)}
    (nd : p.Nodup) (ch : chain stepR p) (inside : ∀ x∈p, x.val<10) :
    chain SparseTransfer.Petersen.adj (p.map old) := by
  induction p with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      obtain ⟨no,nt⟩ := List.nodup_cons.mp nd
      exact ⟨old_adj_step ch.1 (inside a (by simp)) (inside b (by simp))
        (fun h => no (by simp [h])),
        ih nt ch.2 (fun x m => inside x (List.mem_cons_of_mem _ m))⟩

private theorem nodup_ends {V : Type} {q : List V} {x y : V}
    (nd : q.Nodup) (h : q.head? = some x) (t : q.getLast? = some y)
    (sz : 2≤q.length) : x≠y := by
  intro eq
  subst y
  cases q with
  | nil => cases h
  | cons a r =>
    have e : a=x := Option.some.inj h
    subst a
    cases r with
    | nil => simp at sz
    | cons a r =>
      have t' : (a::r).getLast? = some x := by simpa using t
      exact (List.nodup_cons.mp nd).1 (getLast_mem t')

private theorem chain_stays_in_source {p q : List (Fin 28)}
    (c : chain (fun a b => stepR a b ∧ a∈p ∧ b∈p) q)
    (first : ∀ a, q.head?=some a → a∈p) : ∀ x∈q, x∈p := by
  induction q with
  | nil => simp
  | cons a t ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact first _ rfl
    · cases t with
      | nil => cases m
      | cons b t =>
        apply ih c.2 _ x m
        intro z h
        have e : b=z := Option.some.inj h
        exact e ▸ c.1.2.2

theorem no_long : ¬longCycle adj 20 := by
  intro cyc
  obtain ⟨p,u,v,pn,cp,hp,tp,cl,ll,l3⟩ := cyc
  have no26 : 26∉p := by
    intro m
    obtain ⟨x,y,ex,ey,ne⟩ := cycle_vertices_two symm pn cp hp tp cl l3 26 m
    exact ne (((edgeOk_adj ex).2.1 rfl).trans (((edgeOk_adj ey).2.1 rfl).symm))
  have no27 : 27∉p := by
    intro m
    obtain ⟨x,y,ex,ey,ne⟩ := cycle_vertices_two symm pn cp hp tp cl l3 27 m
    exact ne (((edgeOk_adj ex).2.2.2.1 rfl).trans (((edgeOk_adj ey).2.2.2.1 rfl).symm))
  let R := fun a b => adj a b ∧ a∈p ∧ b∈p
  have cycleR : longCycle R 20 := by
    refine ⟨p,u,v,pn,chain_induced p cp (fun _ m => m),hp,tp,?_,ll,l3⟩
    exact ⟨cl,getLast_mem tp,mem_first hp⟩
  have flip : ∀ {a b}, R a b → highFlag a≠highFlag b := fun e => (edgeOk_adj e.1).1
  let S := fun a b => stepR a b ∧ a∈p ∧ b∈p
  have step : ∀ {a b c}, R a b → R b c → highFlag a=true → S a c :=
    fun e f _ => ⟨⟨_,e.1,f.1⟩,e.2.1,f.2.2⟩
  obtain ⟨q,a,b,qn,qc,hq,tq,cl',lg,sg,flag⟩ :=
    alternating_cycle_projection highFlag @flip @step (by decide) cycleR
  have allp : ∀ x∈q, x∈p := by
    apply chain_stays_in_source qc
    intro x eq
    exact (Option.some.inj (hq.symm.trans eq)) ▸ cl'.2.2
  have lim : ∀ x∈q, x.val<10 := by
    intro x m
    have ep := allp x m
    have c := flag x m
    simp [highFlag] at c
    rcases c with c|c
    · exact c
    · have h := x.isLt
      have z : x.val=26 ∨ x.val=27 := by omega
      rcases z with z|z
      · have : x=26 := Fin.ext z
        exact False.elim (no26 (this ▸ ep))
      · have : x=27 := Fin.ext z
        exact False.elim (no27 (this ▸ ep))
  have nd : (q.map old).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ qn
    intro x y xm ym ne eq
    exact ne (Fin.ext ((Nat.mod_eq_of_lt (lim x xm)).symm.trans
      ((congrArg Fin.val eq).trans (Nat.mod_eq_of_lt (lim y ym)))))
  have close := old_adj_step cl'.1 (lim b (getLast_mem tq)) (lim a (mem_first hq)) (nodup_ends qn hq tq (by omega)).symm
  apply SparseTransfer.Petersen.no_hamilton
  exact ⟨q.map old,old a,old b,nd,projected_chain qn (chain_mono (fun e => e.1) _ qc) lim,
    by simpa [List.head?_map,hq], by simpa [List.getLast?_map,tq],close,by simp; omega,by simpa⟩

#print axioms no_long
end LongCyclePartite.Twin20