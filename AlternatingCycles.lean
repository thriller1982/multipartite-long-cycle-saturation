import IndexPaths

namespace LongCyclePartite
namespace Alternating
variable {A B : Type}

def firstSide : Sum A B → Nat
  | .inl _ => 1
  | .inr _ => 0

def lefts : List (Sum A B) → List A
  | [] => []
  | .inl a :: p => a :: lefts p
  | .inr _ :: p => lefts p

theorem mem_lefts (a : A) (p : List (Sum A B)) :
    a ∈ lefts p ↔ Sum.inl a ∈ p := by
  induction p with
  | nil => simp [lefts]
  | cons x q ih => cases x <;> simp [lefts,ih]

theorem nodup_lefts {p : List (Sum A B)} (nd : p.Nodup) : (lefts p).Nodup := by
  induction p with
  | nil => simp [lefts]
  | cons x q ih =>
    have h := List.nodup_cons.mp nd
    cases x with
    | inl a =>
      exact List.nodup_cons.mpr ⟨fun hm => h.1 ((mem_lefts a q).mp hm), ih h.2⟩
    | inr b => exact ih h.2

private theorem lefts_length_cons (x : Sum A B) (p : List (Sum A B)) :
    (lefts (x::p)).length = firstSide x + (lefts p).length := by
  cases x <;> simp [lefts, firstSide, Nat.add_comm]

private theorem opposite {x y : Sum A B} (h : adj x y) :
    firstSide x + firstSide y = 1 := by
  cases x <;> cases y <;> simp_all [adj,firstSide]

theorem alternating_balance {p : List (Sum A B)} {x y : Sum A B}
    (chainP : chain adj (x :: p)) (last : (x :: p).getLast? = some y) :
    (x::p).length + firstSide x + firstSide y = 2 * (lefts (x::p)).length + 1 := by
  induction p generalizing x y with
  | nil =>
    simp at last
    subst y
    cases x <;> simp [lefts,firstSide]
  | cons z q ih =>
    have h := ih chainP.2 (by simpa using last)
    have sides := opposite chainP.1
    simp only [lefts_length_cons, List.length_cons] at h ⊢
    omega

private theorem subLength {V : Type} [BEq V] [LawfulBEq V]
    {p q : List V} (ndp : p.Nodup) (ndq : q.Nodup)
    (sub : ∀ {x}, x ∈ p → x ∈ q) : p.length ≤ q.length := by
  induction p generalizing q with
  | nil => simp
  | cons x p ih =>
    have xp := List.nodup_cons.mp ndp
    have xq : x ∈ q := sub (List.mem_cons_self _ _)
    have ss : ∀ {z}, z ∈ p → z ∈ q.erase x := by
      intro z hz
      have hh : z ≠ x := fun e => xp.1 (e ▸ hz)
      exact (ndq.mem_erase_iff).mpr ⟨hh, sub (List.mem_cons_of_mem _ hz)⟩
    have le := ih xp.2 (ndq.erase x) @ss
    simp only [List.length_erase_of_mem xq] at le
    cases q with
    | nil => cases xq
    | cons y q => simp only [List.length_cons] at le ⊢; omega

theorem finite_forbids_long_cycle (h : Nat) :
    ¬longCycle (adj (A:=Fin h) (B:=Fin (h+1))) (2*h+1) := by
  intro hc
  obtain ⟨p,x,y,nd,cp,hx,hy,closing,hl,_⟩ := hc
  cases p with
  | nil => cases hx
  | cons a q =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst a
    have balance := alternating_balance cp hy
    have s := opposite closing
    have bound : (lefts (x::q)).length ≤ h := by
      have bound := subLength (nodup_lefts nd) (enum_nodup h)
        (fun {z} _ => enum_mem z)
      simpa using bound
    omega

#print axioms alternating_balance
#print axioms finite_forbids_long_cycle
end Alternating
end LongCyclePartite
