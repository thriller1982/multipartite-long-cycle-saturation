import LowerSeparation

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem walk_crosses {ok A : V → Prop} {a b : V} (h : WalkOn R ok a b)
    (ai : A a) (bo : ¬A b) :
    ∃ x y, R x y ∧ A x ∧ ¬A y ∧ ok x ∧ ok y := by
  obtain ⟨p,c,hs,he,all⟩ := h
  obtain ⟨l,r,y,eq,yn,lIn⟩ := split_first_bad A ⟨b,getLast_mem he,bo⟩
  have ne : l≠[] := by
    intro el
    have e : y=a := Option.some.inj (by simpa [eq,el] using hs)
    exact yn (e ▸ ai)
  obtain ⟨x,hx⟩ := some_last_of_nonempty ne
  have E := join_boundary (p:=l) (q:=y::r) (eq ▸ c) hx rfl
  exact ⟨x,y,E,lIn x (getLast_mem hx),yn,
    all x (eq.symm ▸ List.mem_append_left _ (getLast_mem hx)),
    all y (eq.symm ▸ List.mem_append_right _ (List.mem_cons_self _ _))⟩

theorem finite_rank_monotone [BEq V] [LawfulBEq V]
    {vs : List V} {es : List (V × V)}
    (vn : vs.Nodup) (en : es.Nodup)
    (connected : ∀ a b, a∈vs → b∈vs → WalkOn R (fun x => x∈vs) a b)
    (complete : ∀ a b, R a b → (a,b)∈es ∨ (b,a)∈es)
    {inside : List V} {kept : List (V × V)}
    (ne : inside≠[]) (inn : inside.Nodup) (kn : kept.Nodup)
    (inSub : ∀ x∈inside, x∈vs) (edgeSub : ∀ e∈kept, e∈es)
    (attached : ∀ e∈kept, e.1∈inside ∧ e.2∈inside) :
    inside.length + es.length ≥ vs.length + kept.length := by
  have aux : ∀ n : Nat, ∀ I : List V, ∀ E : List (V × V),
      vs.length-I.length=n → I≠[] → I.Nodup → E.Nodup →
      (∀ x∈I, x∈vs) → (∀ e∈E, e∈es) →
      (∀ e∈E, e.1∈I ∧ e.2∈I) →
      I.length + es.length ≥ vs.length + E.length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro I E nEq InN ID ED IV EE Ends
      have Ie : I.length ≤ vs.length := EdgeLists.subLength ID vn (fun e => IV _ e)
      by_cases it : I.length = vs.length
      · have Ek := EdgeLists.subLength ED en (fun e => EE _ e)
        omega
      · have out : ∃ a∈vs, a∉I := by
          apply Classical.byContradiction
          intro no
          have insub : ∀ {a}, a∈vs → a∈I := by
            intro a ha
            apply Classical.byContradiction
            intro h
            exact no ⟨a,ha,h⟩
          have L := EdgeLists.subLength vn ID @insub
          omega
        obtain ⟨b,bm,nb⟩ := out
        obtain ⟨a,am⟩ : ∃ a, a∈I := by
          cases I with
          | nil => exact False.elim (InN rfl)
          | cons a r => exact ⟨a,List.mem_cons_self _ _⟩
        obtain ⟨x,y,edge,xi,ny,_,yv⟩ :=
          walk_crosses (A:=fun u => u∈I) (connected a b (IV a am) bm) am nb
        obtain ⟨e,em,eno,hal,hbl⟩ : ∃ e∈es, e∉E ∧ e.1∈y::I ∧ e.2∈y::I := by
          rcases complete x y edge with h|h
          · exact ⟨(x,y),h,fun t => ny ((Ends _ t).2),
              List.mem_cons_of_mem _ xi,List.mem_cons_self _ _⟩
          · exact ⟨(y,x),h,fun t => ny ((Ends _ t).1),
              List.mem_cons_self _ _,List.mem_cons_of_mem _ xi⟩
        have in2 : ∀ z∈y::I, z∈vs := by
          intro z zm
          rcases List.mem_cons.mp zm with rfl|h
          · exact yv
          · exact IV _ h
        have edge2 : ∀ f∈e::E, f∈es := by
          intro f fm
          rcases List.mem_cons.mp fm with rfl|h
          · exact em
          · exact EE _ h
        have end2 : ∀ f∈e::E, f.1∈y::I ∧ f.2∈y::I := by
          intro f fm
          rcases List.mem_cons.mp fm with rfl|h
          · exact ⟨hal,hbl⟩
          · exact ⟨List.mem_cons_of_mem _ (Ends _ h).1,List.mem_cons_of_mem _ (Ends _ h).2⟩
        have small : vs.length-(y::I).length<n := by
          simp only [List.length_cons]
          omega
        have rec := ih (vs.length-(y::I).length) small (y::I) (e::E) rfl (by simp)
          (List.nodup_cons.mpr ⟨ny,ID⟩) (List.nodup_cons.mpr ⟨eno,ED⟩) in2 edge2 end2
        simp only [List.length_cons] at rec
        omega
  exact aux _ inside kept rfl ne inn kn inSub edgeSub attached

#print axioms finite_rank_monotone
end LowerPath
end LongCyclePartite