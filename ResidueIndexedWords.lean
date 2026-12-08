import ResidueIndexedBase

namespace LongCyclePartite.TwinTransfer.ResidueGap
open LowerPath (EdgeEq)

variable {r s : Nat} (D : Base r s)

def followsAt (keep : Fin s → Bool) (k : Fin s) (x y : Fin r) : Bool :=
  keep k && ((x==(D.endpoints k).1 && y==(D.endpoints k).2) ||
    (x==(D.endpoints k).2 && y==(D.endpoints k).1))

def indexedRoute (keep : Fin s → Bool) : List (Fin r) → List (Fin s) → Bool
  | a::b::p, i::q => followsAt D keep i a b && indexedRoute keep (b::p) q
  | [], [] | [_], [] => true
  | _, _ => false

theorem indexed_implies_scan {keep : Fin s → Bool} {p : List (Fin r)} {q : List (Fin s)}
    (ok : indexedRoute D keep p q=true) : routeOK D keep p=true := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      cases q with
      | nil => cases ok
      | cons e q =>
        have ok' : followsAt D keep e a b=true ∧ indexedRoute D keep (b::p) q=true :=
          Bool.and_eq_true_iff.mp ok
        have ab : follows D keep a b=true :=
          List.any_eq_true.mpr ⟨e,Alternating.enum_mem e,ok'.1⟩
        exact Bool.and_eq_true_iff.mpr ⟨ab,ih ok'.2⟩

def pIndexed (i j : Fin s) (p : List (Fin r)) (q : List (Fin s)) : Bool :=
  distinctFin p && decide (r-2≤p.length) && indexedRoute D (fun k => (k != i) && (k != j)) p q &&
    match p.head?,p.getLast? with
    | some a,some b => onBool D i a && onBool D j b
    | _,_ => false

def qIndexed (x : Fin r) (i : Fin s) (p : List (Fin r)) (q : List (Fin s)) : Bool :=
  distinctFin p && decide (r-(if onBool D i x then 2 else 1)≤p.length) &&
    indexedRoute D (fun k => k != i) p q &&
    match p.head?,p.getLast? with
    | some a,some b => a==x && onBool D i b
    | _,_ => false

def pGoal (i j : Fin s) : Prop :=
  ∃ a b, on D i a ∧ on D j b ∧ longPath (omitTwo D i j) (r-2) a b

def qGoal (x : Fin r) (i : Fin s) : Prop :=
  ∃ y, on D i y ∧ longPath (omitOne D i) (r-(if onBool D i x then 2 else 1)) x y

theorem pIndexed_sound {i j : Fin s} {p : List (Fin r)} {q : List (Fin s)}
    (h : pIndexed D i j p q=true) : pGoal D i j := by
  apply pCheck_sound D (p:=p)
  unfold pIndexed at h
  unfold pCheck
  simp only [Bool.and_eq_true,and_assoc] at h ⊢
  exact ⟨h.1,h.2.1,indexed_implies_scan D h.2.2.1,h.2.2.2⟩

theorem qIndexed_sound {i : Fin s} {x : Fin r} {p : List (Fin r)} {q : List (Fin s)}
    (h : qIndexed D x i p q=true) : qGoal D x i := by
  apply qCheck_sound D (p:=p)
  unfold qIndexed at h
  unfold qCheck
  simp only [Bool.and_eq_true,and_assoc] at h ⊢
  exact ⟨h.1,h.2.1,indexed_implies_scan D h.2.2.1,h.2.2.2⟩

theorem pGoal_rev {i j : Fin s} (h : pGoal D i j) : pGoal D j i := by
  obtain ⟨a,b,ai,bj,path⟩ := h
  have sym : ∀ {x y}, omitTwo D i j x y → omitTwo D i j y x := by
    rintro x y ⟨k,ok,e⟩
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨k,ok,Or.inr ⟨b,a⟩⟩
    · exact ⟨k,ok,Or.inl ⟨b,a⟩⟩
  obtain ⟨l,nd,c,f,t,n⟩ := path_reverse @sym path
  have mono {x y} : omitTwo D i j x y → omitTwo D j i x y := by
    rintro ⟨k,d,h⟩
    exact ⟨k,d.symm,h⟩
  exact ⟨b,a,bj,ai,l,nd,chain_mono @mono l c,f,t,n⟩

theorem fromGoals (closed : ¬longCycle (oldAdj D) (r-1))
    (p : ∀ i j, i.val<j.val → pGoal D i j)
    (q : ∀ x i, qGoal D x i) : GapPaths D where
  forbids := closed
  edge_edge i j ne := by
    by_cases ij : i.val<j.val
    · exact p i j ij
    · exact pGoal_rev D (p j i (by have e : i.val≠j.val := fun h=>ne (Fin.ext h); omega))
  old_edge_near i x h := by
    have b := (onBool_true D).mpr h
    simpa [qGoal,b] using q x i
  old_edge_far i x h := by
    have b : onBool D i x = false := by
      cases e : onBool D i x
      · rfl
      · exact False.elim (h ((onBool_true D).mp e))
    simpa [qGoal,b] using q x i

#print axioms pIndexed_sound
#print axioms qIndexed_sound
#print axioms fromGoals
end LongCyclePartite.TwinTransfer.ResidueGap

