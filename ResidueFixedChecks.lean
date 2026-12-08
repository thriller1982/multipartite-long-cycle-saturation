import ResidueGapTransfer

namespace LongCyclePartite.TwinTransfer.ResidueGap

variable {r s : Nat} (D : Base r s)

def follows (keep : Fin s → Bool) (x y : Fin r) : Bool :=
  (Alternating.enum s).any fun i =>
    keep i && ((x==(D.endpoints i).1 && y==(D.endpoints i).2) ||
      (x==(D.endpoints i).2 && y==(D.endpoints i).1))

theorem follows_sound {keep : Fin s → Bool} {x y : Fin r} (h : follows D keep x y=true) :
    oldWhen D (fun i => keep i=true) x y := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hi
  exact ⟨i,hi.1,hi.2⟩

def routeOK (keep : Fin s → Bool) : List (Fin r) → Bool
  | x::y::p => follows D keep x y && routeOK keep (y::p)
  | _ => true

theorem routeOK_sound (keep : Fin s → Bool) (p : List (Fin r))
    (ok : routeOK D keep p=true) : chain (oldWhen D (fun i => keep i=true)) p := by
  induction p with
  | nil => trivial
  | cons x p ih =>
    cases p with
    | nil => trivial
    | cons y p =>
      have h : follows D keep x y=true ∧ routeOK D keep (y::p)=true := by simpa [routeOK] using ok
      exact ⟨follows_sound D h.1,ih h.2⟩

def distinctFin : List (Fin r) → Bool
  | [] => true
  | x::t => (!t.contains x) && distinctFin t

theorem distinctFin_sound (p : List (Fin r)) (ok : distinctFin p=true) : p.Nodup := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have h : x∉p ∧ distinctFin p=true := by simpa [distinctFin] using ok
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩

def onBool (j : Fin s) (x : Fin r) : Bool :=
  (x==(D.endpoints j).1) || (x==(D.endpoints j).2)

theorem onBool_true {j : Fin s} {x : Fin r} : onBool D j x=true ↔ on D j x := by
  simp [onBool,on]

def pCheck (i j : Fin s) (p : List (Fin r)) : Bool :=
  distinctFin p && decide (r-2≤p.length) && routeOK D (fun k => (k != i) && (k != j)) p &&
    match p.head?,p.getLast? with
    | some x,some y => onBool D i x && onBool D j y
    | _,_ => false

def qCheck (x : Fin r) (i : Fin s) (p : List (Fin r)) : Bool :=
  distinctFin p && decide (r-(if onBool D i x then 2 else 1)≤p.length) &&
    routeOK D (fun k => k != i) p &&
    match p.head?,p.getLast? with
    | some a,some b => a==x && onBool D i b
    | _,_ => false

theorem pCheck_sound {i j : Fin s} {p : List (Fin r)} (h : pCheck D i j p=true) :
    ∃ x y, on D i x ∧ on D j y ∧ longPath (omitTwo D i j) (r-2) x y := by
  cases h₁ : p.head? <;> cases h₂ : p.getLast? <;> simp [pCheck,h₁,h₂,and_assoc] at h
  rename_i a b
  have c := routeOK_sound D (fun k => (k != i) && (k != j)) p h.2.2.1
  have step {x y} (e : oldWhen D (fun k => ((k != i) && (k != j))=true) x y) : omitTwo D i j x y := by
    obtain ⟨g,good,m⟩ := e
    have q : g≠i ∧ g≠j := by simpa using good
    exact ⟨g,q,m⟩
  exact ⟨a,b,(onBool_true D).mp h.2.2.2.1,(onBool_true D).mp h.2.2.2.2,
    ⟨p,distinctFin_sound p h.1,chain_mono @step p c,h₁,h₂,h.2.1⟩⟩

theorem qCheck_sound {i : Fin s} {x : Fin r} {p : List (Fin r)} (h : qCheck D x i p=true) :
    ∃ y, on D i y ∧ longPath (omitOne D i) (r-(if onBool D i x then 2 else 1)) x y := by
  cases h₁ : p.head? <;> cases h₂ : p.getLast? <;> simp [qCheck,h₁,h₂,and_assoc] at h
  rename_i a b
  have c := routeOK_sound D (fun k => k != i) p h.2.2.1
  have step {x y} (e : oldWhen D (fun k => (k != i)=true) x y) : omitOne D i x y := by
    obtain ⟨g,good,m⟩ := e
    exact ⟨g,by simpa using good,m⟩
  have ax : a=x := h.2.2.2.1
  exact ⟨b,(onBool_true D).mp h.2.2.2.2,
    ⟨p,distinctFin_sound p h.1,chain_mono @step p c,h₁.trans (congrArg some ax),h₂,h.2.1⟩⟩

#print axioms pCheck_sound
#print axioms qCheck_sound
end LongCyclePartite.TwinTransfer.ResidueGap


