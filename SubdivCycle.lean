import LowerContract

namespace LongCyclePartite
namespace LowerPath

private theorem next_high {V : Type} {R : V → V → Prop} {flag : V → Bool}
    (flip : ∀ {a b}, R a b → flag a≠flag b)
    {a b : V} (ea : flag a=true) (e : R a b) : flag b=false := by
  cases h : flag b with
  | false => rfl
  | true => exact False.elim (flip e (ea.trans h.symm))

theorem alternating_pair_projection {V : Type} {R S : V → V → Prop} (flag : V → Bool)
    (flip : ∀ {a b}, R a b → flag a≠flag b)
    (step : ∀ {a b c}, R a b → R b c → flag a=true → S a c)
    (p : List V) {a z t : V} (head : p.head? = some a) (last : p.getLast? = some t)
    (c : chain R p) (close : R t z) (ha : flag a=true) (hz : flag z=true) :
    ∃ b, (p.filter flag).head? = some a ∧ (p.filter flag).getLast? = some b ∧
      chain S (p.filter flag) ∧ S b z ∧ p.length=2*(p.filter flag).length := by
  cases p with
  | nil => cases head
  | cons u q =>
    have e : u=a := Option.some.inj head
    subst u
    cases q with
    | nil =>
      have e : a=t := Option.some.inj last
      subst t
      exact False.elim (flip close (ha.trans hz.symm))
    | cons v q =>
      have hv := next_high @flip ha c.1
      cases q with
      | nil =>
        have e : v=t := Option.some.inj last
        subst t
        have h : ([a,v].filter flag) = [a] := by simp [ha,hv]
        rw [h]
        exact ⟨a,rfl,rfl,trivial,step c.1 close ha,rfl⟩
      | cons w q =>
        have hw : flag w=true := by
          cases h : flag w with
          | true => rfl
          | false => exact False.elim (flip c.2.1 (hv.trans h.symm))
        have fin : (w::q).getLast? = some t := by simpa using last
        obtain ⟨b,hb,lb,paths,edge,l⟩ :=
          alternating_pair_projection flag @flip @step (w::q) rfl fin c.2.2 close hw hz
        have h : (a::v::w::q).filter flag = a::((w::q).filter flag) := by
          simp [ha,hv,List.filter_cons]
        rw [h]
        refine ⟨b,rfl,?_,chain_prepend paths hb (step c.1 c.2.1 ha),edge,?_⟩
        · rw [List.getLast?_cons,lb]; rfl
        · simp only [List.length_cons] at l ⊢
          omega
termination_by p.length

theorem alternating_cycle_projection {V : Type} {R S : V → V → Prop} (flag : V → Bool)
    (flip : ∀ {a b}, R a b → flag a≠flag b)
    (step : ∀ {a b c}, R a b → R b c → flag a=true → S a c)
    {ell : Nat} (el : 6≤ell) (cyc : longCycle R ell) :
    ∃ (q : List V) (a b : V), q.Nodup ∧ chain S q ∧ q.head? = some a ∧ q.getLast? = some b ∧
      S b a ∧ ell≤2*q.length ∧ 3≤q.length ∧ ∀ x∈q, flag x := by
  obtain ⟨p,a,b,pn,pc,hp,lp,cp,pl,sz⟩ := cyc
  have build : ∀ (t : List V) (x y : V), t.Nodup → chain R t → t.head? = some x →
      t.getLast? = some y → R y x → flag x=true → ell≤t.length →
      ∃ (q : List V) (a b : V), q.Nodup ∧ chain S q ∧ q.head? = some a ∧ q.getLast? = some b ∧
        S b a ∧ ell≤2*q.length ∧ 3≤q.length ∧ ∀ x∈q, flag x := by
    intro t x y nd ct ht lt ex hx tl
    obtain ⟨b,hq,lq,ch,eb,lg⟩ := alternating_pair_projection flag @flip @step t ht lt ct ex hx hx
    exact ⟨t.filter flag,x,b,nd.filter _,ch,hq,lq,eb,by omega,by omega,
      fun z hm => (List.mem_filter.mp hm).2⟩
  by_cases ha : flag a=true
  · exact build p a b pn pc hp lp cp ha pl
  · have cha : flag a=false := by cases h : flag a <;> simp_all
    cases p with
    | nil => cases hp
    | cons x q =>
      have eq : x=a := Option.some.inj hp
      subst x
      cases q with
      | nil => simp at sz
      | cons x t =>
        have hx : flag x=true := by
          cases h : flag x with
          | true => rfl
          | false => exact False.elim (flip pc.1 (cha.trans h.symm))
        have nd : ((x::t)++[a]).Nodup :=
          Alternating.nodup_add_last _ _ (List.nodup_cons.mp pn).1 (List.nodup_cons.mp pn).2
        have last : (x::t).getLast? = some b := by simpa using lp
        have cc := chain_append_one pc.2 last cp
        have lf : ((x::t)++[a]).getLast? = some a := by rw [List.getLast?_append]; rfl
        exact build ((x::t)++[a]) x a nd cc rfl lf pc.1 hx (by simp at pl ⊢; omega)

#print axioms alternating_pair_projection
#print axioms alternating_cycle_projection
end LowerPath
end LongCyclePartite