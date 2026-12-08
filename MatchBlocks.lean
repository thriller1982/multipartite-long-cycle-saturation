import MatchCore
namespace LongCyclePartite
namespace MatchBlocks

variable {A B : Type}

def weave : List (List B × A) → List B → List (A ⊕ B)
  | [], last => last.map Sum.inr
  | (p,x)::q, last => p.map Sum.inr ++ Sum.inl x :: weave q last

def rights (q : List (List B × A)) (last : List B) : List B :=
  (q.flatMap Prod.fst) ++ last

@[simp] theorem rights_cons (p : List B) (x : A) (q : List (List B × A)) (last : List B) :
    rights ((p,x)::q) last = p ++ rights q last := by
  simp [rights,List.append_assoc]

theorem length_weave (q : List (List B × A)) (last : List B) :
    (weave q last).length = (rights q last).length + q.length := by
  induction q with
  | nil => simp [weave,rights]
  | cons p q ih =>
    obtain ⟨p,x⟩ := p
    simp [weave,ih]
    omega

theorem mem_left (q : List (List B × A)) (last : List B) (a : A) :
    Sum.inl a ∈ weave q last ↔ a ∈ q.map Prod.snd := by
  induction q with
  | nil => simp [weave]
  | cons p q ih =>
    obtain ⟨p,x⟩ := p
    simp [weave,ih]

theorem mem_right (q : List (List B × A)) (last : List B) (b : B) :
    Sum.inr b ∈ weave q last ↔ b ∈ rights q last := by
  induction q with
  | nil => simp [weave,rights]
  | cons p q ih =>
    obtain ⟨p,x⟩ := p
    simp [weave,ih]

theorem nodup_weave (q : List (List B × A)) (last : List B)
    (an : (q.map Prod.snd).Nodup) (bn : (rights q last).Nodup) :
    (weave q last).Nodup := by
  induction q with
  | nil => exact EdgeLists.map_nd _ Sum.inr.inj bn
  | cons p q ih =>
    obtain ⟨p,x⟩ := p
    rw [rights_cons] at bn
    obtain ⟨n1,n2,n3⟩ := List.pairwise_append.mp bn
    have aand := List.nodup_cons.mp an
    change (p.map Sum.inr ++ Sum.inl x :: weave q last).Nodup
    refine EdgeLists.append_nd (EdgeLists.map_nd _ Sum.inr.inj n1)
      (List.nodup_cons.mpr ⟨fun hm => aand.1 ((mem_left q last x).mp hm), ih aand.2 n2⟩) ?_
    intro u hu v hv e
    subst v
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    rcases List.mem_cons.mp hv with hev | hvt
    · cases hev
    · exact n3 b hb b ((mem_right q last b).mp hvt) rfl

theorem append_chain {V : Type} {R : V → V → Prop} {p q : List V} {x y : V}
    (cp : chain R p) (cq : chain R q) (last : p.getLast? = some x)
    (first : q.head? = some y) (e : R x y) : chain R (p++q) := by
  induction p with
  | nil => cases last
  | cons a t ih =>
    cases t with
    | nil =>
      simp at last
      subst a
      exact chain_prepend cq first e
    | cons b t =>
      exact ⟨cp.1, ih cp.2 (by simpa using last)⟩

private theorem last_some (b : B) (p : List B) : ∃ c, (b::p).getLast? = some c := by
  induction p generalizing b with
  | nil => exact ⟨b,rfl⟩
  | cons d p ih => obtain ⟨c,hc⟩ := ih d; exact ⟨c, by simpa using hc⟩

variable {a t i : Nat}

theorem chain_weave (q : List (List (MatchCore.Right t i) × Fin a))
    (last : List (MatchCore.Right t i))
    (good : ∀ p ∈ q, p.1 ≠ [] ∧ chain (MatchCore.R (a:=a)) (p.1.map Sum.inr))
    (tail : chain (MatchCore.R (a:=a)) (last.map Sum.inr)) :
    chain MatchCore.R (weave q last) ∧
      (weave q last = [] ∨ ∃ b, (weave q last).head? = some (.inr b)) := by
  induction q with
  | nil =>
    cases last with
    | nil => exact ⟨tail,Or.inl rfl⟩
    | cons b r => exact ⟨tail,Or.inr ⟨b,rfl⟩⟩
  | cons p q ih =>
    obtain ⟨p,x⟩ := p
    obtain ⟨ne,ch⟩ := good (p,x) (by simp)
    obtain ⟨tailC,stuff⟩ := ih (fun z hz => good z (List.mem_cons_of_mem _ hz))
    have step : chain MatchCore.R (Sum.inl x :: weave q last) := by
      rcases stuff with hl | ⟨b,hb⟩
      · simp [hl,chain]
      · exact chain_prepend tailC hb (Or.inl trivial)
    cases p with
    | nil => exact False.elim (ne rfl)
    | cons b p =>
      obtain ⟨c,hc⟩ := last_some b p
      refine ⟨append_chain (x:=Sum.inr c) ch step ?_ rfl (Or.inl trivial),Or.inr ⟨b,rfl⟩⟩
      rw [List.getLast?_map,hc]
      rfl

theorem head_of_first {p : List B} {x : A} {q : List (List B × A)} {last : List B}
    {b : B} (h : p.head? = some b) :
    (weave ((p,x)::q) last).head? = some (.inr b) := by
  cases p with
  | nil => cases h
  | cons c p => simp at h; subst c; rfl

theorem last_of_tail {q : List (List B × A)} {last : List B} {b : B}
    (h : last.getLast? = some b) :
    (weave q last).getLast? = some (.inr b) := by
  induction q with
  | nil => simp [weave,List.getLast?_map,h]
  | cons p q ih =>
    obtain ⟨p,x⟩ := p
    simp [weave,List.getLast?_append,List.getLast?_cons,ih]

theorem last_of_final_left (q : List (List B × A)) (p : List B) (x : A) :
    (weave (q++[(p,x)]) []).getLast? = some (.inl x) := by
  induction q with
  | nil => simp [weave,List.getLast?_append]
  | cons v q ih =>
    obtain ⟨r,z⟩ := v
    simp [weave,List.getLast?_append,List.getLast?_cons,ih]

#print axioms nodup_weave
#print axioms chain_weave
end MatchBlocks
end LongCyclePartite