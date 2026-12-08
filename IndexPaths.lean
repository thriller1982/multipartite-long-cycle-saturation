import Alternating

namespace LongCyclePartite
namespace Alternating

def enum : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (enum n).map Fin.succ

@[simp] theorem enum_length (n : Nat) : (enum n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [enum, ih]

theorem enum_mem {n : Nat} (x : Fin n) : x ∈ enum n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    refine Fin.cases ?_ (fun y => ?_) x
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (ih y))

theorem enum_nodup (n : Nat) : (enum n).Nodup := by
  induction n with
  | zero => simp [enum]
  | succ n ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨i, _, he⟩ := List.mem_map.mp hm
      have hh := congrArg Fin.val he
      simp at hh
    · exact List.Pairwise.map Fin.succ (fun x y h e => h (Fin.succ_inj.mp e)) ih

private theorem zip_projs {A B : Type} (xs : List A) (ys : List B)
    (len : xs.length = ys.length) :
    ((xs.zip ys).map Prod.fst = xs) ∧ ((xs.zip ys).map Prod.snd = ys) :=
  ⟨List.map_fst_zip _ _ (Nat.le_of_eq len), List.map_snd_zip _ _ (Nat.le_of_eq len.symm)⟩

theorem finite_right_right {h : Nat} (hh : 0 < h) (b z : Fin (h+1)) (ne : b ≠ z) :
    longPath (adj (A:=Fin h) (B:=Fin (h+1))) (2*h+1) (.inr b) (.inr z) := by
  let a : Fin h := ⟨0,hh⟩
  let xs := (enum h).erase a
  let ys := ((enum (h+1)).erase b).erase z
  have hz : z ∈ (enum (h+1)).erase b :=
    ((enum_nodup (h+1)).mem_erase_iff).mpr ⟨Ne.symm ne, enum_mem z⟩
  have yl : ys.length = h-1 := by
    simp [ys, List.length_erase_of_mem hz, List.length_erase_of_mem (enum_mem b)]
  have xl : xs.length = h-1 := by
    simp [xs, List.length_erase_of_mem (enum_mem a)]
  let ps := xs.zip ys
  obtain ⟨px,py⟩ := zip_projs xs ys (xl.trans yl.symm)
  change ps.map Prod.fst = xs at px
  change ps.map Prod.snd = ys at py
  have hxs : xs.Nodup := (enum_nodup _).erase _
  have hbase : ((enum (h+1)).erase b).Nodup := (enum_nodup _).erase _
  have hys : ys.Nodup := hbase.erase _
  have plen : ps.length+1 = h := by
    simp [ps,xl,yl]
    omega
  have lengthEq : 2 * (ps.length+1)+1 = 2*h+1 := by rw [plen]
  rw [← lengthEq]
  apply path_right_right b z ps a
  · rw [List.map_append, px]
    exact nodup_add_last xs a (List.Nodup.not_mem_erase (enum_nodup _)) hxs
  · rw [List.map_append, py]
    exact nodup_add_last ys z (List.Nodup.not_mem_erase hbase) hys
  · rw [List.map_append, py]
    simp only [List.map_cons, List.map_nil, Prod.snd, List.mem_append, List.mem_singleton,
      not_or]
    exact ⟨fun hm => List.Nodup.not_mem_erase (enum_nodup _) (List.mem_of_mem_erase hm), ne⟩

theorem finite_right_left {h : Nat} (hh : 0 < h) (b : Fin (h+1)) (z : Fin h) :
    longPath (adj (A:=Fin h) (B:=Fin (h+1))) (2*h) (.inr b) (.inl z) := by
  let b' : Fin (h+1) := if b.val = 0 then ⟨1,by omega⟩ else 0
  have hne : b' ≠ b := by
    intro he
    have e := congrArg Fin.val he
    by_cases h : b.val = 0 <;> simp [b',h] at e
    exact h e.symm
  let xs := (enum h).erase z
  let ys := ((enum (h+1)).erase b).erase b'
  have hb' : b' ∈ (enum (h+1)).erase b :=
    ((enum_nodup (h+1)).mem_erase_iff).mpr ⟨hne, enum_mem b'⟩
  have yl : ys.length = h-1 := by
    simp [ys, List.length_erase_of_mem hb', List.length_erase_of_mem (enum_mem b)]
  have xl : xs.length = h-1 := by
    simp [xs, List.length_erase_of_mem (enum_mem z)]
  let ps := xs.zip ys
  obtain ⟨px,py⟩ := zip_projs xs ys (xl.trans yl.symm)
  change ps.map Prod.fst = xs at px
  change ps.map Prod.snd = ys at py
  have plen : 2*ps.length+2 = 2*h := by
    simp [ps,xl,yl]
    omega
  rw [← plen]
  apply path_right_left b ps z
  · rw [px]; exact (enum_nodup _).erase _
  · rw [py]; exact ((enum_nodup _).erase _).erase _
  · rw [py]
    exact fun hm => List.Nodup.not_mem_erase (enum_nodup _) (List.mem_of_mem_erase hm)
  · rw [px]
    exact List.Nodup.not_mem_erase (enum_nodup _)

#print axioms finite_right_right
#print axioms finite_right_left
end Alternating
end LongCyclePartite
