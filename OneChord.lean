import OddEdges
namespace LongCyclePartite
namespace OneChord

variable {A B : Type}

def edge (s t : B) : Sum A B → Sum A B → Prop :=
  addEdge Alternating.adj (.inr s) (.inr t)

theorem symm {s t : B} {x y : Sum A B} (e : edge s t x y) : edge s t y x := by
  rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply Or.inl
    cases x <;> cases y <;> exact e
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)

def fault (x y : Sum A B) : Nat :=
  match x,y with
  | .inr _,.inr _ => 1
  | _,_ => 0

def faults : List (Sum A B) → Nat
  | x::y::xs => fault x y + faults (y::xs)
  | _ => 0

theorem step {s t : B} {x y : Sum A B} (c : edge s t x y) :
    Alternating.firstSide x + Alternating.firstSide y + fault x y = 1 := by
  rcases c with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases x <;> cases y <;> simp_all [Alternating.adj,Alternating.firstSide,fault]
  · rfl
  · rfl

theorem fault_shape {s t : B} {x y : Sum A B} (c : edge s t x y)
    (nz : fault x y ≠ 0) :
    (x = .inr s ∧ y = .inr t) ∨ (x = .inr t ∧ y = .inr s) := by
  rcases c with e | e
  · cases x <;> cases y <;> simp_all [Alternating.adj,fault]
  · exact e

theorem faults_zero {s t : B} {p : List (Sum A B)} (c : chain (edge s t) p)
    (absent : Sum.inr s ∉ p ∨ Sum.inr t ∉ p) :
    faults p = 0 := by
  induction p with
  | nil => rfl
  | cons x q ih =>
    cases q with
    | nil => rfl
    | cons y q =>
      have nz : fault x y = 0 := by
        apply Classical.byContradiction
        intro hn
        rcases fault_shape c.1 hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at absent
      have tail : Sum.inr s ∉ y::q ∨ Sum.inr t ∉ y::q := by
        simp only [List.mem_cons, not_or] at absent ⊢
        exact absent.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
      change fault x y + faults (y::q) = 0
      rw [nz,ih c.2 tail]

theorem faults_le_one {s t : B} {p : List (Sum A B)} (c : chain (edge s t) p)
    (nd : p.Nodup) : faults p ≤ 1 := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons x q ih =>
    cases q with
    | nil => exact Nat.zero_le _
    | cons y q =>
      obtain ⟨notmem,nodup⟩ := List.nodup_cons.mp nd
      change fault x y + faults (y::q) ≤ 1
      by_cases hz : fault x y = 0
      · simpa [hz] using ih c.2 nodup
      · have tail : faults (y::q) = 0 := by
          apply faults_zero c.2
          rcases fault_shape c.1 hz with ⟨rfl,_⟩ | ⟨rfl,_⟩
          · exact Or.inl notmem
          · exact Or.inr notmem
        obtain hs := step c.1
        omega

private theorem lefts_cons (x : Sum A B) (p : List (Sum A B)) :
    (Alternating.lefts (x::p)).length = Alternating.firstSide x + (Alternating.lefts p).length := by
  cases x <;> simp [Alternating.lefts,Alternating.firstSide,Nat.add_comm]

theorem balance {s t : B} {p : List (Sum A B)} {x y : Sum A B}
    (c : chain (edge s t) (x::p)) (last : (x::p).getLast? = some y) :
    (x::p).length + Alternating.firstSide x + Alternating.firstSide y =
      2 * (Alternating.lefts (x::p)).length + 1 + faults (x::p) := by
  induction p generalizing x y with
  | nil =>
    simp at last
    subst y
    cases x <;> simp [Alternating.lefts,Alternating.firstSide,faults]
  | cons z q ih =>
    have h := ih c.2 (by simpa using last)
    have sides := step c.1
    simp only [lefts_cons, List.length_cons] at h ⊢
    change q.length + 1 + 1 + Alternating.firstSide x + Alternating.firstSide y =
      2 * (Alternating.firstSide x + (Alternating.firstSide z + (Alternating.lefts q).length)) +
        1 + (fault x z + faults (z::q))
    omega

theorem boundary_fault_bound {s t : B} {x y : Sum A B} {p : List (Sum A B)}
    (c : chain (edge s t) (x::p)) (nd : (x::p).Nodup)
    (last : (x::p).getLast? = some y) (closing : edge s t y x)
    (size : 3 ≤ (x::p).length) : faults (x::p) + fault y x ≤ 1 := by
  by_cases hz : fault y x = 0
  · simpa [hz] using faults_le_one c nd
  cases p with
  | nil => simp at size
  | cons z q =>
    cases q with
    | nil => simp at size
    | cons w q =>
      obtain ⟨noX,ndTail⟩ := List.nodup_cons.mp nd
      obtain ⟨noZ,_⟩ := List.nodup_cons.mp ndTail
      have hy : y ∈ w::q := getLast_mem (by simpa using last)
      have xne : x ≠ y := fun e => noX (List.mem_cons_of_mem _ (e ▸ hy))
      have tail : faults (z::w::q) = 0 := by
        apply faults_zero c.2
        rcases fault_shape closing hz with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact Or.inr noX
        · exact Or.inl noX
      have fst : fault x z = 0 := by
        apply Classical.byContradiction
        intro hn
        have zy : z = y := by
          rcases fault_shape closing hz with ⟨hy,hx⟩ | ⟨hy,hx⟩ <;>
            rcases fault_shape c.1 hn with ⟨hx',hz'⟩ | ⟨hx',hz'⟩
          · exact False.elim (xne (hx'.trans hy.symm))
          · exact hz'.trans hy.symm
          · exact hz'.trans hy.symm
          · exact False.elim (xne (hx'.trans hy.symm))
        exact noZ (zy.symm ▸ hy)
      change fault x z + faults (z::w::q) + fault y x ≤ 1
      have e := step closing
      omega

theorem forbids_long_cycle {h : Nat} (s t : Fin (h+2)) :
    ¬longCycle (edge (A:=Fin h) s t) (2*h+2) := by
  intro hc
  obtain ⟨p,x,y,nd,cp,hx,hy,closing,hl,sz⟩ := hc
  cases p with
  | nil => cases hx
  | cons a q =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst a
    have bal := balance cp hy
    have e := step closing
    have fb := boundary_fault_bound cp nd hy closing sz
    have lb : (Alternating.lefts (x::q)).length ≤ h := by
      have b := EdgeLists.subLength (Alternating.nodup_lefts nd)
        (Alternating.enum_nodup h) (fun {z} _ => Alternating.enum_mem z)
      simpa using b
    omega

#print axioms forbids_long_cycle
end OneChord
end LongCyclePartite