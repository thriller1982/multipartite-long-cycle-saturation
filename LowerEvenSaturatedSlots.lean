import LowerEvenSlots

namespace LongCyclePartite
namespace LowerPath

theorem full_charge_exhausts_incidence {V J K : Type} [BEq V] [LawfulBEq V] [BEq K] [LawfulBEq K]
    {tickets : List J} (tn : tickets.Nodup) (assign : J → V) (x : V)
    (mark : J → K) (inj : ∀ {a b}, mark a=mark b → a=b)
    (extra : List K) (f : K → V×V)
    (nr : ∀ j∈extra, (f j).1≠(f j).2)
    (loc : ∀ t∈tickets, assign t=x → mark t∈extra ∧ (x=(f (mark t)).1 ∨ x=(f (mark t)).2))
    (tight : countCharges tickets assign x=degreeAt (extra.map f) x)
    {j : K} (jm : j∈extra) (touch : x=(f j).1 ∨ x=(f j).2) :
    ∃ t∈tickets, mark t=j ∧ assign t=x := by
  let S := (tickets.filter (fun j => x==assign j)).map mark
  let T := extra.filter (fun j => x==(f j).1 || x==(f j).2)
  have ss : S.Nodup := EdgeLists.map_nd mark @inj (tn.filter _)
  have st : ∀ {p}, p∈S → p∈T := by
    intro p pm
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp pm
    obtain ⟨et,eq⟩ := List.mem_filter.mp em
    obtain ⟨h,n⟩ := loc e et (beq_iff_eq.mp eq).symm
    exact List.mem_filter.mpr ⟨h,by simpa using n⟩
  have eqLen : S.length=T.length := by
    rw [countCharges_filter,degreeAt_filter_edges extra f x nr] at tight
    simpa [S,T] using tight
  have jT : j∈T := List.mem_filter.mpr ⟨jm,by simpa using touch⟩
  have jS : j∈S := by
    apply Classical.byContradiction
    intro no
    have sub : ∀ {y}, y∈S → y∈T.erase j := by
      intro y ym
      have ne : y≠j := fun e => no (e ▸ ym)
      exact (List.mem_erase_of_ne ne).mpr (st ym)
    have h := sub_length_left_nodup ss @sub
    rw [eqLen,List.length_erase_of_mem jT] at h
    have nz : 0<T.length := by
      generalize eq : T=L at jT ⊢
      cases L with
      | nil => cases jT
      | cons a t => simp
    omega
  obtain ⟨t,tm,h⟩ := List.mem_map.mp jS
  obtain ⟨te,eq⟩ := List.mem_filter.mp tm
  exact ⟨t,te,h,(beq_iff_eq.mp eq).symm⟩

namespace Skeleton
variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

theorem touches_gives_positive (Q : Skeleton G A vs es)
    {x : CoreV k n} {j : ThreadKey (CoreV k n)} (jm : j∈Q.extra)
    (touch : x=(Q.get j).a ∨ x=(Q.get j).b) :
    1≤degreeAt Q.extraEdges x := by
  let sig := endsKey ∘ Q.get
  have nr : ∀ t∈Q.extra, (sig t).1≠(sig t).2 := by
    intro t tm ne
    have d := localThread_distinct (Q.sound t (Q.extraSub t tm))
    rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
    · exact d (a.trans (ne.trans b.symm))
    · exact d (a.trans (ne.symm.trans b.symm))
  let L := Q.extra.filter (fun j => x==(sig j).1 || x==(sig j).2)
  have m : j∈L := by
    apply List.mem_filter.mpr
    refine ⟨jm,?_⟩
    rcases endsKey_ends (Q.get j) with ⟨a,b⟩|⟨a,b⟩ <;> rcases touch with h|h
    · simp [sig,h.trans a]
    · simp [sig,h.trans b]
    · simp [sig,h.trans a]
    · simp [sig,h.trans b]
  change 1≤degreeAt (Q.extra.map sig) x
  rw [degreeAt_filter_edges Q.extra sig x nr]
  change 1≤L.length
  generalize eq : L=T at m ⊢
  cases T with
  | nil => cases m
  | cons a t => simp

theorem tight_vertex_charges_every_extra (Q : Skeleton G A vs es)
    (exactE : ExactEdges G es)
    (assign : CoreV k n×CoreV k n → CoreV k n)
    (assigns : ∀ e∈doubleEdges G A es,
       assign e=(Q.get (.double e)).a ∨ assign e=(Q.get (.double e)).b)
    {x : CoreV k n} (tight : countCharges (doubleEdges G A es) assign x=degreeAt Q.extraEdges x)
    {j : ThreadKey (CoreV k n)} (jm : j∈Q.extra)
    (touch : x=(Q.get j).a ∨ x=(Q.get j).b) :
    ∃ e∈doubleEdges G A es, ThreadKey.double e=j ∧ assign e=x := by
  let sig := endsKey ∘ Q.get
  have ofKey {t} (h : x=(Q.get t).a ∨ x=(Q.get t).b) : x=(sig t).1 ∨ x=(sig t).2 := by
    rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
    · exact h.elim (fun h => Or.inl (h.trans a)) (fun h => Or.inr (h.trans b))
    · exact h.elim (fun h => Or.inr (h.trans a)) (fun h => Or.inl (h.trans b))
  have dn : (doubleEdges G A es).Nodup := (edge_inside_nd exactE.1 A).filter _
  have nr : ∀ t∈Q.extra, (sig t).1≠(sig t).2 := by
    intro t tm ne
    have d := localThread_distinct (Q.sound t (Q.extraSub t tm))
    rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
    · exact d (a.trans (ne.trans b.symm))
    · exact d (a.trans (ne.symm.trans b.symm))
  have loc : ∀ e∈doubleEdges G A es, assign e=x →
      ThreadKey.double e∈Q.extra ∧ (x=(sig (.double e)).1 ∨ x=(sig (.double e)).2) := by
    rintro ⟨a,b⟩ em e
    exact ⟨Q.doubleIn a b em,ofKey (e ▸ assigns _ em)⟩
  exact full_charge_exhausts_incidence dn assign x ThreadKey.double (fun h => ThreadKey.double.inj h)
    Q.extra sig nr loc tight jm (ofKey touch)

end Skeleton

#print axioms full_charge_exhausts_incidence
#print axioms Skeleton.tight_vertex_charges_every_extra
end LowerPath
end LongCyclePartite