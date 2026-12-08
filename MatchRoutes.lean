import MatchBlocks

namespace LongCyclePartite
namespace MatchRoutes
open MatchBlocks
open MatchCore (Core Right R)
open Alternating (enum enum_mem enum_nodup)
variable {a t i : Nat}

def Good (p : List (Right t i)) : Prop :=
  p ≠ [] ∧ chain (R (a:=a)) (p.map Sum.inr)

private theorem flat_rights {bs : List (List B)} {xs : List A} {tail : List B}
    (h : bs.length = xs.length) :
    rights (bs.zip xs) tail = bs.flatten ++ tail := by
  have hm := List.map_fst_zip bs xs (Nat.le_of_eq h)
  unfold rights
  calc
    (bs.zip xs).flatMap Prod.fst ++ tail = ((bs.zip xs).map Prod.fst).flatten ++ tail := by
      have f : ∀ q : List (List B × A), q.flatMap Prod.fst = (q.map Prod.fst).flatten := by
        intro q
        induction q with
        | nil => rfl
        | cons p q ih => simp [ih]
      rw [f]
    _ = bs.flatten ++ tail := by rw [hm]

private theorem found_head {bs : List (List B)} {xs : List A} {tail p : List B} {b : B}
    (hs : bs.head? = some p) (hp : p.head? = some b) (h : bs.length = xs.length) :
    (weave (bs.zip xs) tail).head? = some (.inr b) := by
  cases bs with
  | nil => cases hs
  | cons q qs =>
    cases xs with
    | nil => simp at h
    | cons x r =>
      simp at hs
      subst q
      exact head_of_first hp

private theorem last_left_via_map {q : List (List B × A)} {x : A}
    (h : (q.map Prod.snd).getLast? = some x) :
    (weave q []).getLast? = some (.inl x) := by
  rw [List.getLast?_map] at h
  cases hh : q.getLast? with
  | none => simp [hh] at h
  | some p =>
    obtain ⟨p,z⟩ := p
    simp [hh] at h
    subst z
    obtain ⟨r,rfl⟩ := List.getLast?_eq_some_iff.mp hh
    exact last_of_final_left r p x

private theorem zip_chain_nd (bs : List (List (Right t i))) (xs : List (Fin a))
    (tail : List (Right t i)) (hx : bs.length = xs.length)
    (an : xs.Nodup) (bn : (bs.flatten ++ tail).Nodup)
    (good : ∀ p ∈ bs, Good (a:=a) p)
    (tailC : chain (R (a:=a)) (tail.map Sum.inr)) :
    (weave (bs.zip xs) tail).Nodup ∧ chain R (weave (bs.zip xs) tail) := by
  refine ⟨nodup_weave _ _ ?_ ?_, (chain_weave _ _ ?_ tailC).1⟩
  · rw [List.map_snd_zip _ _ (Nat.le_of_eq hx.symm)]
    exact an
  · rw [flat_rights hx]
    exact bn
  · intro p hp
    have fstmem : p.1 ∈ (bs.zip xs).map Prod.fst := List.mem_map_of_mem _ hp
    rw [List.map_fst_zip _ _ (Nat.le_of_eq hx)] at fstmem
    exact good _ fstmem

theorem right_right_from_blocks {ell : Nat} (bs : List (List (Right t i)))
    (tail first : List (Right t i)) (b z : Right t i)
    (sz : bs.length = a) (len : ell ≤ (bs.flatten ++ tail).length + a)
    (bn : (bs.flatten ++ tail).Nodup) (good : ∀ p ∈ bs, Good (a:=a) p)
    (tailG : Good (a:=a) tail) (hf : bs.head? = some first)
    (hb : first.head? = some b) (hz : tail.getLast? = some z) :
    longPath (R (a:=a)) ell (.inr b) (.inr z) := by
  let xs := enum a
  have eqsize : bs.length = xs.length := by simpa [xs]
  obtain ⟨nd,ch⟩ := zip_chain_nd bs xs tail eqsize (enum_nodup a) bn good tailG.2
  refine ⟨weave (bs.zip xs) tail,nd,ch,found_head hf hb eqsize,last_of_tail hz,?_⟩
  rw [length_weave,flat_rights eqsize,List.length_zip, Nat.min_eq_left (Nat.le_of_eq eqsize),sz]
  exact len

theorem right_left_from_blocks {ell : Nat} (bs : List (List (Right t i)))
    (first : List (Right t i)) (b : Right t i) (z : Fin a)
    (sz : bs.length = a) (len : ell ≤ bs.flatten.length + a)
    (bn : bs.flatten.Nodup) (good : ∀ p ∈ bs, Good (a:=a) p)
    (hf : bs.head? = some first) (hb : first.head? = some b) :
    longPath (R (a:=a)) ell (.inr b) (.inl z) := by
  let xs := (enum a).erase z ++ [z]
  have xnd : xs.Nodup := Alternating.nodup_add_last _ _
    (List.Nodup.not_mem_erase (enum_nodup a)) ((enum_nodup a).erase _)
  have xl : xs.length = a := by
    have za := z.isLt
    simp [xs,List.length_erase_of_mem (enum_mem z)]
    omega
  have eqsize := sz.trans xl.symm
  obtain ⟨nd,ch⟩ := zip_chain_nd bs xs [] eqsize xnd (by simpa) good trivial
  refine ⟨weave (bs.zip xs) [],nd,ch,found_head hf hb eqsize,
    last_left_via_map ?_,?_⟩
  · rw [List.map_snd_zip _ _ (Nat.le_of_eq eqsize.symm)]
    simp [xs,List.getLast?_append]
  · rw [length_weave,flat_rights eqsize,List.length_zip,Nat.min_eq_left (Nat.le_of_eq eqsize),sz]
    simpa using len

#print axioms right_right_from_blocks
#print axioms right_left_from_blocks
end MatchRoutes
end LongCyclePartite