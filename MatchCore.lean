import EvenTheorem

namespace LongCyclePartite
namespace MatchCore

abbrev Right (t i : Nat) := (Fin t × Bool) ⊕ Fin i
abbrev Core (a t i : Nat) := Fin a ⊕ Right t i

def side (j : Fin t) (b : Bool) : Core a t i := .inr (.inl (j,b))

def mark : Core a t i → Core a t i → Option (Fin t)
  | .inr (.inl (j,b)), .inr (.inl (k,d)) =>
      if j = k ∧ b ≠ d then some j else none
  | _, _ => none

def R (x y : Core a t i) : Prop := Alternating.adj x y ∨ (mark x y).isSome

theorem mark_shape {x y : Core a t i} {j : Fin t} (e : mark x y = some j) :
    ∃ b : Bool, x = side j b ∧ y = side j (!b) := by
  cases x with
  | inl x => cases y <;> simp [mark] at e
  | inr x =>
    cases x with
    | inr x => cases y <;> simp [mark] at e
    | inl x =>
      obtain ⟨jx,b⟩ := x
      cases y with
      | inl y => simp [mark] at e
      | inr y =>
        cases y with
        | inr y => simp [mark] at e
        | inl y =>
          obtain ⟨jy,c⟩ := y
          cases b <;> cases c <;> simp [mark] at e
          · rcases e with ⟨rfl,rfl⟩
            exact ⟨false,rfl,rfl⟩
          · rcases e with ⟨rfl,rfl⟩
            exact ⟨true,rfl,rfl⟩

theorem mark_mates (j : Fin t) (b : Bool) :
    mark (side (a:=a) (i:=i) j b) (side j (!b)) = some j := by
  cases b <;> simp [mark, side]

theorem mark_end_swap {x y : Core a t i} {j : Fin t} (e : mark x y = some j) :
    mark y x = some j := by
  obtain ⟨b,rfl,rfl⟩ := mark_shape e
  simpa using mark_mates (a:=a) (i:=i) j (!b)

theorem symm {x y : Core a t i} (e : R x y) : R y x := by
  rcases e with h|m
  · apply Or.inl
    cases x <;> cases y <;> exact h
  · cases h : mark x y with
    | none => simp [h] at m
    | some j => exact Or.inr (by simp [mark_end_swap h])

def marks : List (Core a t i) → List (Fin t)
  | x::y::q =>
      match mark x y with
      | none => marks (y::q)
      | some j => j :: marks (y::q)
  | _ => []

theorem endpoints_of_mem {p : List (Core a t i)} {j : Fin t} (hm : j ∈ marks p) :
    ∀ b : Bool, side j b ∈ p := by
  induction p with
  | nil => simp [marks] at hm
  | cons x q ih =>
    cases q with
    | nil => simp [marks] at hm
    | cons y q =>
      intro b
      cases e : mark x y with
      | none =>
        exact List.mem_cons_of_mem _ (ih (by simpa [marks,e] using hm) b)
      | some k =>
        simp only [marks,e,List.mem_cons] at hm
        rcases hm with he | ht
        · subst k
          obtain ⟨d,rfl,rfl⟩ := mark_shape e
          cases d <;> cases b <;> simp
        · exact List.mem_cons_of_mem _ (ih ht b)

theorem marks_nd {p : List (Core a t i)} (nd : p.Nodup) : (marks p).Nodup := by
  induction p with
  | nil => simp [marks]
  | cons x q ih =>
    cases q with
    | nil => simp [marks]
    | cons y q =>
      obtain ⟨noX,nd'⟩ := List.nodup_cons.mp nd
      cases e : mark x y with
      | none => simpa [marks,e] using ih nd'
      | some j =>
        simp only [marks,e,List.nodup_cons]
        refine ⟨?_,ih nd'⟩
        intro hm
        obtain ⟨b,rfl,_⟩ := mark_shape e
        exact noX (endpoints_of_mem hm b)

def debit (x y : Core a t i) : Nat := if (mark x y).isSome then 1 else 0

theorem step {x y : Core a t i} (c : R x y) :
    Alternating.firstSide x + Alternating.firstSide y + debit x y = 1 := by
  rcases c with al | ed
  · cases x with
    | inl x => cases y <;> simp_all [Alternating.adj,Alternating.firstSide,mark,debit]
    | inr x =>
      cases y with
      | inl y =>
        cases x <;> simp [mark,debit,Alternating.firstSide]
      | inr y => cases al
  · cases h : mark x y with
    | none => simp [h] at ed
    | some j =>
      obtain ⟨d,rfl,rfl⟩ := mark_shape h
      unfold debit
      rw [h]
      rfl

private theorem lefts_cons (x : Core a t i) (p : List (Core a t i)) :
    (Alternating.lefts (x::p)).length = Alternating.firstSide x + (Alternating.lefts p).length := by
  cases x <;> simp [Alternating.lefts,Alternating.firstSide,Nat.add_comm]

theorem marks_cons_length (x y : Core a t i) (q : List (Core a t i)) :
    (marks (x::y::q)).length = debit x y + (marks (y::q)).length := by
  cases h : mark x y <;> simp [marks,h,debit,Nat.add_comm]

theorem balance {x y : Core a t i} {p : List (Core a t i)}
    (c : chain R (x::p)) (last : (x::p).getLast? = some y) :
    (x::p).length + Alternating.firstSide x + Alternating.firstSide y =
      2 * (Alternating.lefts (x::p)).length + 1 + (marks (x::p)).length := by
  induction p generalizing x y with
  | nil =>
    simp at last
    subst y
    cases x <;> simp [Alternating.lefts,Alternating.firstSide,marks]
  | cons z q ih =>
    have h := ih c.2 (by simpa using last)
    have sides := step c.1
    simp only [lefts_cons, List.length_cons, marks_cons_length] at h ⊢
    omega

theorem same_start_mark {x y z : Core a t i} {j : Fin t}
    (m1 : mark x y = some j) (m2 : mark x z = some j) : y = z := by
  obtain ⟨b,rfl,rfl⟩ := mark_shape m1
  obtain ⟨d,hd,rfl⟩ := mark_shape m2
  have he : b = d := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hd))
  subst d
  rfl

theorem closing_new {x y : Core a t i} {p : List (Core a t i)} {j : Fin t}
    (nd : (x::p).Nodup) (last : (x::p).getLast? = some y)
    (size : 3 ≤ (x::p).length) (m : mark y x = some j) :
    j ∉ marks (x::p) := by
  cases p with
  | nil => simp at size
  | cons z q =>
    cases q with
    | nil => simp at size
    | cons w q =>
      obtain ⟨noX,nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨noZ,_⟩ := List.nodup_cons.mp nd'
      have hy : y ∈ w::q := getLast_mem (by simpa using last)
      have absent : j ∉ marks (z::w::q) := by
        intro hm
        obtain ⟨b,_,rfl⟩ := mark_shape m
        exact noX (endpoints_of_mem hm (!b))
      cases e : mark x z with
      | none => simpa only [marks,e] using absent
      | some k =>
        simp only [marks,e,List.mem_cons,not_or]
        refine ⟨?_,absent⟩
        intro ej
        subst k
        have zy := same_start_mark e (mark_end_swap m)
        exact noZ (zy.symm ▸ hy)

theorem bound {x y : Core a t i} {p : List (Core a t i)}
    (nd : (x::p).Nodup) (last : (x::p).getLast? = some y)
    (size : 3 ≤ (x::p).length) :
    (marks (x::p)).length + debit y x ≤ t := by
  let ms := marks (x::p)
  have dn := marks_nd nd
  cases e : mark y x with
  | none =>
    have b := EdgeLists.subLength dn (Alternating.enum_nodup t)
      (fun {j} _ => Alternating.enum_mem j)
    simpa [debit,e] using b
  | some j =>
    have h := List.nodup_cons.mpr ⟨closing_new nd last size e,dn⟩
    have b := EdgeLists.subLength h (Alternating.enum_nodup t)
      (fun {j} _ => Alternating.enum_mem j)
    simpa [debit,e,Nat.add_comm] using b

theorem forbids {a t i : Nat} : ¬longCycle (R (a:=a) (t:=t) (i:=i)) (2*a+t+1) := by
  rintro ⟨p,x,y,nd,ch,hx,hy,cl,hl,sz⟩
  cases p with
  | nil => cases hx
  | cons z q =>
    simp at hx
    subst z
    have b := balance ch hy
    have de := step cl
    have bd := bound nd hy sz
    have la : (Alternating.lefts (x::q)).length ≤ a := by
      have l := EdgeLists.subLength (Alternating.nodup_lefts nd)
        (Alternating.enum_nodup a) (fun {j} _ => Alternating.enum_mem j)
      simpa using l
    omega

#print axioms marks_nd
#print axioms closing_new
#print axioms forbids
end MatchCore
end LongCyclePartite