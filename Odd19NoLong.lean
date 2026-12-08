import Odd19Graph
import SubdivCycle
import PetersenNoHamilton

namespace LongCyclePartite.Odd19
open LowerPath

def old (x : Fin 25) : Fin 10 := ⟨x.val%10,Nat.mod_lt _ (by decide)⟩
def ends (x : Fin 25) : Fin 10×Fin 10 :=
  ([(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(6,8),(7,9),(8,5),
    (9,6),(0,5),(1,6),(2,7),(3,8),(4,9)] :
     List (Fin 10×Fin 10))[x.val-10]?.getD (0,0)

def oldInc (u v : Fin 25) : Prop :=
  u.val<10 → (old u=(ends v).1 ∨ old u=(ends v).2) ∧
    SparseTransfer.Petersen.adj (ends v).1 (ends v).2
instance (u v : Fin 25) : Decidable (oldInc u v) := by
  unfold oldInc SparseTransfer.Petersen.adj
  infer_instance

def edgeOk (u v : Fin 25) : Prop :=
  highFlag u≠highFlag v ∧
  oldInc u v ∧ oldInc v u

instance (u v : Fin 25) : Decidable (edgeOk u v) := by unfold edgeOk; infer_instance

private theorem edgeOk_swap {u v : Fin 25} (e : edgeOk u v) : edgeOk v u := by
  exact ⟨e.1.symm,e.2.2,e.2.1⟩

theorem edgeOk_adj {u v : Fin 25} (e : adj u v) : edgeOk u v := by
  have h : coreEdges.all (fun w => decide (edgeOk w.1 w.2)) = true := by decide
  rcases (complete u v).mp e with e|e
  · exact of_decide_eq_true (List.all_eq_true.mp h _ e)
  · exact edgeOk_swap (of_decide_eq_true (List.all_eq_true.mp h _ e))

def stepR (a b : Fin 25) : Prop := ∃ x, adj a x ∧ adj x b

private theorem old_adj_step {u v : Fin 25} (e : stepR u v)
    (hu : u.val<10) (hv : v.val<10) (ne : u≠v) : SparseTransfer.Petersen.adj (old u) (old v) := by
  obtain ⟨z,uz,zv⟩ := e
  obtain ⟨a,ae⟩ := (edgeOk_adj uz).2.1 hu
  obtain ⟨b,_⟩ := (edgeOk_adj zv).2.2 hv
  have val {x : Fin 25} (hx : x.val<10) : (old x).val=x.val := Nat.mod_eq_of_lt hx
  have distinct := fun h : old u=old v => ne (Fin.ext ((val hu).symm.trans ((congrArg Fin.val h).trans (val hv))))
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim (distinct (a.trans b.symm))
  · simpa [a,b] using ae
  · simpa [a,b] using SparseTransfer.Petersen.symm ae
  · exact False.elim (distinct (a.trans b.symm))

private theorem projected_chain {p : List (Fin 25)}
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

theorem no_long : ¬longCycle adj 19 := by
  intro cyc
  have flip : ∀ {a b}, adj a b → highFlag a≠highFlag b := fun e => (edgeOk_adj e).1
  have step : ∀ {a b c}, adj a b → adj b c → highFlag a=true → stepR a c :=
    fun e f _ => ⟨_,e,f⟩
  obtain ⟨q,a,b,qn,qc,hq,tq,cl',lg,sg,flag⟩ :=
    alternating_cycle_projection highFlag @flip @step (by decide) cyc
  have lim : ∀ x∈q, x.val<10 := fun x m => of_decide_eq_true (flag x m)
  have nd : (q.map old).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ qn
    intro x y xm ym ne eq
    exact ne (Fin.ext ((Nat.mod_eq_of_lt (lim x xm)).symm.trans
      ((congrArg Fin.val eq).trans (Nat.mod_eq_of_lt (lim y ym)))))
  have close := old_adj_step cl' (lim b (getLast_mem tq)) (lim a (mem_first hq)) (nodup_ends qn hq tq (by omega)).symm
  apply SparseTransfer.Petersen.no_hamilton
  exact ⟨q.map old,old a,old b,nd,projected_chain qn qc lim,
    by simpa [List.head?_map,hq], by simpa [List.getLast?_map,tq],close,by simp; omega,by simpa⟩

#print axioms no_long
end LongCyclePartite.Odd19