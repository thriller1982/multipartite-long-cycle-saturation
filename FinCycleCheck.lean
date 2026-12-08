import SparseEdges
namespace LongCyclePartite
namespace FinCycleCheck
open Alternating (enum enum_mem enum_nodup)
variable {L : Nat}

def canClose (a : Fin L → Fin L → Bool) (start : Fin L) :
    Nat → Fin L → List (Fin L) → Bool
  | 0, last, _ => a last start
  | fuel+1, last, used =>
    (enum L).any fun w => (!used.contains w) && a last w &&
      canClose a start fuel w (w::used)

theorem certifies {a : Fin L → Fin L → Bool} {start u v : Fin L}
    {p used : List (Fin L)}
    (nd : p.Nodup) (disj : ∀ x ∈ p, x ∉ used)
    (ch : chain (fun x y => a x y = true) (u::p))
    (last : (u::p).getLast? = some v) (cl : a v start = true) :
    canClose a start p.length u used = true := by
  induction p generalizing u v used with
  | nil =>
    simp at last
    subst v
    exact cl
  | cons x q ih =>
    change ((enum L).any fun w => (!used.contains w) && a u w &&
      canClose a start q.length w (w::used)) = true
    apply List.any_eq_true.mpr
    refine ⟨x,enum_mem x,?_⟩
    have dd := List.nodup_cons.mp nd
    have cx : (!used.contains x) = true := by
      simpa using disj x (List.mem_cons_self _ _)
    have dq : ∀ y ∈ q, y ∉ x::used := by
      intro y ym my
      rcases List.mem_cons.mp my with he|mm
      · exact dd.1 (he ▸ ym)
      · exact disj y (List.mem_cons_of_mem _ ym) mm
    rw [cx,ch.1,ih dd.2 dq ch.2 (by simpa using last) cl]
    rfl

def check (a : Fin L → Fin L → Bool) : Bool :=
  (enum L).any fun u => canClose a u (L-1) u [u]

theorem forbids {a : Fin L → Fin L → Bool} (h : check a = false) :
    ¬longCycle (fun x y => a x y = true) L := by
  rintro ⟨p,x,y,nd,ch,hx,hy,cl,len,_⟩
  have b := EdgeLists.subLength nd (enum_nodup L) (fun {x} _ => enum_mem x)
  cases p with
  | nil => cases hx
  | cons z q =>
    simp at hx
    subst z
    obtain ⟨noX,nd'⟩ := List.nodup_cons.mp nd
    have eq : q.length = L-1 := by simp at len b; omega
    have test : canClose a x (L-1) x [x] = true := by
      rw [← eq]
      apply certifies nd' ?_ ch hy cl
      intro r hr hr'
      simp only [List.mem_singleton] at hr'
      exact noX (hr' ▸ hr)
    have res : check a = true := List.any_eq_true.mpr ⟨x,enum_mem x,test⟩
    rw [h] at res
    cases res

def chainOK (a : Fin L → Fin L → Bool) : List (Fin L) → Bool
  | u::v::q => a u v && chainOK a (v::q)
  | _ => true

theorem chain_checked (a : Fin L → Fin L → Bool) :
    ∀ p : List (Fin L), chainOK a p = true → chain (fun x y => a x y = true) p
  | [], _ => trivial
  | [_], _ => trivial
  | u::v::q, h => by
    have h' : a u v = true ∧ chainOK a (v::q) = true := by simpa [chainOK] using h
    exact ⟨h'.1,chain_checked a (v::q) h'.2⟩

def nodupOK : List (Fin L) → Bool
  | [] => true
  | x::q => !q.contains x && nodupOK q

theorem nodup_checked : ∀ p : List (Fin L), nodupOK p = true ↔ p.Nodup
  | [] => by simp [nodupOK]
  | x::q => by
    simp [nodupOK,List.nodup_cons,nodup_checked q]

def pathCondition (a : Fin L → Fin L → Bool) (x y : Fin L) (p : List (Fin L)) : Bool :=
  (x==y) || (nodupOK p && (p.head? == some x) && (p.getLast? == some y) &&
    chainOK a p && decide ((if a x y then L-1 else L) ≤ p.length))

theorem path_checked {a : Fin L → Fin L → Bool} {x y : Fin L} {p : List (Fin L)}
    (h : pathCondition a x y p = true) (ne : x ≠ y) :
    longPath (fun u v => a u v = true) (if a x y then L-1 else L) x y := by
  have res : p.Nodup ∧ p.head? = some x ∧ p.getLast? = some y ∧
      chainOK a p = true ∧ (if a x y then L-1 else L) ≤ p.length := by
    simpa [pathCondition,ne,and_assoc,nodup_checked] using h
  exact ⟨p,res.1,chain_checked a p res.2.2.2.1,res.2.1,res.2.2.1,res.2.2.2.2⟩

theorem all_pairs {R : Fin L → Fin L → Bool}
    (h : (enum L).all (fun u => (enum L).all (R u)) = true) : ∀ u v, R u v = true := by
  intro u v
  exact List.all_eq_true.mp (List.all_eq_true.mp h u (enum_mem u)) v (enum_mem v)

def canCloseList (adj : Fin L → List (Fin L)) (start : Fin L) :
    Nat → Fin L → List (Fin L) → Bool
  | 0, last, _ => (adj last).contains start
  | fuel+1, last, used =>
    (adj last).any fun w => (!used.contains w) && canCloseList adj start fuel w (w::used)

theorem certifies_list {adj : Fin L → List (Fin L)} {start u v : Fin L}
    {p used : List (Fin L)}
    (nd : p.Nodup) (disj : ∀ x ∈ p, x ∉ used)
    (ch : chain (fun x y => y ∈ adj x) (u::p))
    (last : (u::p).getLast? = some v) (cl : start ∈ adj v) :
    canCloseList adj start p.length u used = true := by
  induction p generalizing u v used with
  | nil =>
    simp at last
    subst v
    simpa [canCloseList] using cl
  | cons x q ih =>
    change ((adj u).any fun w => (!used.contains w) &&
      canCloseList adj start q.length w (w::used)) = true
    apply List.any_eq_true.mpr
    refine ⟨x,ch.1,?_⟩
    have dd := List.nodup_cons.mp nd
    have cx : (!used.contains x) = true := by
      simpa using disj x (List.mem_cons_self _ _)
    have dq : ∀ y ∈ q, y ∉ x::used := by
      intro y ym my
      rcases List.mem_cons.mp my with he|mm
      · exact dd.1 (he ▸ ym)
      · exact disj y (List.mem_cons_of_mem _ ym) mm
    rw [cx,ih dd.2 dq ch.2 (by simpa using last) cl]
    rfl

theorem forbids_list {adj : Fin L → List (Fin L)}
    (h : ∀ u, canCloseList adj u (L-1) u [u] = false) :
    ¬longCycle (fun x y => y ∈ adj x) L := by
  rintro ⟨p,x,y,nd,ch,hx,hy,cl,len,_⟩
  have b := EdgeLists.subLength nd (enum_nodup L) (fun {x} _ => enum_mem x)
  cases p with
  | nil => cases hx
  | cons z q =>
    simp at hx
    subst z
    obtain ⟨noX,nd'⟩ := List.nodup_cons.mp nd
    have eq : q.length = L-1 := by simp at len b; omega
    have test : canCloseList adj x (L-1) x [x] = true := by
      rw [← eq]
      apply certifies_list nd' ?_ ch hy cl
      intro r hr hr'
      simp only [List.mem_singleton] at hr'
      exact noX (hr' ▸ hr)
    rw [h] at test
    cases test

theorem ten_cases (x : Fin 10) :
    x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by
  have l := x.isLt
  have v : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨
      x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 := by omega
  rcases v with v|v|v|v|v|v|v|v|v|v
  · exact Or.inl (Fin.ext v)
  · exact Or.inr (Or.inl (Fin.ext v))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext v)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext v)))))))))

def pathConditionAt (a : Fin L → Fin L → Bool) (x y : Fin L) (lim : Nat)
    (p : List (Fin L)) : Bool :=
  (x==y) || (nodupOK p && (p.head? == some x) && (p.getLast? == some y) &&
    chainOK a p && decide (lim ≤ p.length))

theorem path_checked_at {a : Fin L → Fin L → Bool} {x y : Fin L}
    {lim : Nat} {p : List (Fin L)}
    (h : pathConditionAt a x y lim p = true) (ne : x ≠ y) :
    longPath (fun u v => a u v = true) lim x y := by
  have res : p.Nodup ∧ p.head? = some x ∧ p.getLast? = some y ∧
      chainOK a p = true ∧ lim ≤ p.length := by
    simpa [pathConditionAt,ne,and_assoc,nodup_checked] using h
  exact ⟨p,res.1,chain_checked a p res.2.2.2.1,res.2.1,res.2.2.1,res.2.2.2.2⟩

theorem eleven_cases (x : Fin 11) :
    x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 := by
  have l := x.isLt
  have v : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 := by omega
  rcases v with v|v|v|v|v|v|v|v|v|v|v
  · exact (Or.inl (Fin.ext v))
  · exact (Or.inr (Or.inl (Fin.ext v)))
  · exact (Or.inr (Or.inr (Or.inl (Fin.ext v))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext v)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext v)))))))))))

#print axioms path_checked_at

#print axioms forbids_list

#print axioms forbids
#print axioms path_checked
end FinCycleCheck
end LongCyclePartite