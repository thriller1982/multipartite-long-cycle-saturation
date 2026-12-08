import SaturationBridge

namespace LongCyclePartite
namespace Alternating
variable {A B : Type}

def adj : Sum A B → Sum A B → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | _, _ => False

def cells : List (A × B) → List (Sum A B)
  | [] => []
  | (a,b) :: ps => .inl a :: .inr b :: cells ps

@[simp] theorem length_cells (ps : List (A × B)) :
    (cells ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p
    simp [cells, ih]
    omega

@[simp] theorem mem_left (x : A) (ps : List (A × B)) :
    Sum.inl x ∈ cells ps ↔ x ∈ ps.map Prod.fst := by
  induction ps with
  | nil => simp [cells]
  | cons p ps ih =>
    cases p
    simp [cells, ih]

@[simp] theorem mem_right (x : B) (ps : List (A × B)) :
    Sum.inr x ∈ cells ps ↔ x ∈ ps.map Prod.snd := by
  induction ps with
  | nil => simp [cells]
  | cons p ps ih =>
    cases p
    simp [cells, ih]

theorem nodup_cells (ps : List (A × B)) (ha : (ps.map Prod.fst).Nodup)
    (hb : (ps.map Prod.snd).Nodup) : (cells ps).Nodup := by
  induction ps with
  | nil => simp [cells]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.map_cons, List.nodup_cons] at ha hb
    simp only [cells, List.nodup_cons, List.mem_cons, Sum.inl_ne_inr,
      false_or, mem_left, mem_right]
    exact ⟨ha.1, hb.1, ih ha.2 hb.2⟩

theorem chain_start (b : B) (ps : List (A × B)) :
    chain adj (.inr b :: cells ps) := by
  induction ps generalizing b with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨a,d⟩ := p
    exact ⟨trivial, trivial, ih d⟩

theorem getLast_start_append (b : B) (ps : List (A × B)) (a : A) (z : B) :
    (Sum.inr b :: cells (ps ++ [(a,z)])).getLast? = some (.inr z) := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨c,d⟩ := p
    simpa [cells] using ih d

theorem chain_finish (b : B) (ps : List (A × B)) (a : A) :
    chain adj (.inr b :: (cells ps ++ [.inl a])) := by
  induction ps generalizing b with
  | nil => exact ⟨trivial,trivial⟩
  | cons p ps ih =>
    obtain ⟨c,d⟩ := p
    exact ⟨trivial, trivial, ih d⟩

theorem nodup_add_last {V : Type} (xs : List V) (x : V)
    (hx : x ∉ xs) (hxs : xs.Nodup) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy : x ≠ y := fun h => hx (by simp [h])
    have hn : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    have hnd := List.nodup_cons.mp hxs
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton,
      not_or]
    exact ⟨⟨hnd.1, Ne.symm hy⟩, ih hn hnd.2⟩

theorem path_right_right (b z : B) (ps : List (A × B)) (a : A)
    (ha : ((ps ++ [(a,z)]).map Prod.fst).Nodup)
    (hb : ((ps ++ [(a,z)]).map Prod.snd).Nodup)
    (hstart : b ∉ (ps ++ [(a,z)]).map Prod.snd) :
    longPath (adj (A:=A) (B:=B)) (2 * (ps.length+1)+1) (.inr b) (.inr z) := by
  refine ⟨.inr b :: cells (ps ++ [(a,z)]), ?_, chain_start b _, rfl,
    getLast_start_append b ps a z, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun hm => hstart ((mem_right b _).mp hm),
      nodup_cells _ ha hb⟩
  · simp [Nat.add_comm]

theorem path_right_left (b : B) (ps : List (A × B)) (z : A)
    (ha : (ps.map Prod.fst).Nodup)
    (hb : (ps.map Prod.snd).Nodup)
    (hstart : b ∉ ps.map Prod.snd) (hend : z ∉ ps.map Prod.fst) :
    longPath (adj (A:=A) (B:=B)) (2*ps.length+2) (.inr b) (.inl z) := by
  refine ⟨.inr b :: (cells ps ++ [.inl z]), ?_, chain_finish b ps z, rfl, ?_, ?_⟩
  · change ((Sum.inr b :: cells ps) ++ [Sum.inl z]).Nodup
    apply nodup_add_last
    · simp [hend]
    · exact List.nodup_cons.mpr ⟨fun hm => hstart ((mem_right b _).mp hm),
        nodup_cells _ ha hb⟩
  · change ((Sum.inr b :: cells ps) ++ [Sum.inl z]).getLast? = _
    rw [List.getLast?_append]
    rfl
  · simp

#print axioms path_right_right
#print axioms path_right_left
end Alternating
end LongCyclePartite
