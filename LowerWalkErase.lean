import LowerFiniteBlocks

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem duplicate_split {p : List V} (nd : ¬p.Nodup) :
    ∃ (l m r : List V) (x : V), p=l++x::(m++x::r) := by
  induction p with
  | nil => exact False.elim (nd (by simp))
  | cons a q ih =>
    classical
    by_cases hm : a∈q
    · obtain ⟨m,r,he⟩ := List.append_of_mem hm
      exact ⟨[],m,r,a,congrArg (List.cons a) he⟩
    · have hq : ¬q.Nodup := fun h => nd (List.nodup_cons.mpr ⟨hm,h⟩)
      obtain ⟨l,m,r,x,e⟩ := ih hq
      exact ⟨a::l,m,r,x,congrArg (List.cons a) e⟩

theorem chain_splice_at {l r : List V} {x : V}
    (a : chain R (l++[x])) (b : chain R (x::r)) :
    chain R (l++x::r) := by
  cases r with
  | nil => exact a
  | cons z r =>
    have last : (l++[x]).getLast? = some x := by rw [List.getLast?_append]; rfl
    have cp := chain_join a b.2 last rfl b.1
    simpa [List.append_assoc] using cp

theorem remove_repetition {p : List V} {ok : V → Prop} {a b : V}
    (ch : chain R p) (hs : p.head? = some a) (he : p.getLast? = some b)
    (all : ∀ x∈p, ok x) (bad : ¬p.Nodup) :
    ∃ q : List V, q.length < p.length ∧ chain R q ∧
      q.head? = some a ∧ q.getLast? = some b ∧ ∀ x∈q, ok x := by
  obtain ⟨l,m,r,x,rfl⟩ := duplicate_split bad
  let L := l++[x]
  have cl : chain R L := by
    have c := ch
    change chain R (l++x::(m++x::r)) at c
    have e : l++x::(m++x::r) = L++(m++x::r) := by simp [L,List.append_assoc]
    rw [e] at c
    exact chain_left _ _ c
  have cr : chain R (x::r) := by
    have e : l++x::(m++x::r) = (L++m)++x::r := by simp [L,List.append_assoc]
    rw [e] at ch
    exact chain_right _ _ ch
  refine ⟨l++x::r,?_,chain_splice_at cl cr,?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons]
    omega
  · cases l with
    | nil => exact hs
    | cons z l => exact hs
  · have le : (l++x::r).getLast?=(l++x::(m++x::r)).getLast? := by
      cases r with
      | nil =>
        simp only [List.getLast?_append,List.getLast?_cons,List.getLast?_nil,Option.none_or]
        have e : (m++[x]).getLast? = some x := by rw [List.getLast?_append]; rfl
        simp [e]
      | cons z r =>
        simp only [List.getLast?_append,List.getLast?_cons]
        cases h : (z::r).getLast? with
        | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp h))
        | some z => simp [h]
    exact le.trans he
  · intro z hz
    rcases List.mem_append.mp hz with hl|ht
    · exact all z (List.mem_append_left _ hl)
    · rcases List.mem_cons.mp ht with rfl|hm
      · exact all _ (List.mem_append_right _ (List.mem_cons_self _ _))
      · exact all z (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))))

theorem walk_has_simple_path {ok : V → Prop} {a b : V}
    (h : WalkOn R ok a b) :
    ∃ p : List V, p.Nodup ∧ chain R p ∧ p.head? = some a ∧ p.getLast? = some b ∧ ∀ x∈p, ok x := by
  obtain ⟨p,c,s,t,all⟩ := h
  have aux : ∀ n : Nat, ∀ q : List V, q.length=n → chain R q →
      q.head? = some a → q.getLast? = some b → (∀ x∈q, ok x) →
      ∃ p : List V, p.Nodup ∧ chain R p ∧ p.head? = some a ∧ p.getLast? = some b ∧ ∀ x∈p, ok x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro q len c hs he okQ
      by_cases good : q.Nodup
      · exact ⟨q,good,c,hs,he,okQ⟩
      · obtain ⟨r,lt,cr,sr,er,orr⟩ := remove_repetition c hs he okQ good
        exact ih r.length (len ▸ lt) r rfl cr sr er orr
  exact aux _ p rfl c s t all

#print axioms walk_has_simple_path
end LowerPath
end LongCyclePartite