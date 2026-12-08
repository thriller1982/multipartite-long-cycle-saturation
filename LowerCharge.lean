import LowerNested
import QuarterBudget

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

def highBit (h : V → Bool) (x : V) : Nat := if h x then 1 else 0
def labelBit {D : Nat} (tag : V → V → Option (Fin D)) (x y : V) : Nat :=
  if (tag x y).isSome then 1 else 0

def routeLabels {D : Nat} (tag : V → V → Option (Fin D)) : List V → List (Fin D)
  | x::y::p =>
      match tag x y with
      | none => routeLabels tag (y::p)
      | some j => j::routeLabels tag (y::p)
  | _ => []

theorem labelVertices {D : Nat} {tag : V → V → Option (Fin D)}
    {p : List V} {j : Fin D} (hm : j ∈ routeLabels tag p) :
    ∃ x ∈ p, ∃ y ∈ p, tag x y = some j := by
  induction p with
  | nil => cases hm
  | cons x q ih =>
    cases q with
    | nil => cases hm
    | cons y q =>
      cases h : tag x y with
      | none =>
        obtain ⟨a,ma,b,mb,c⟩ := ih (by simpa [routeLabels,h] using hm)
        exact ⟨a,List.mem_cons_of_mem _ ma,b,List.mem_cons_of_mem _ mb,c⟩
      | some k =>
        simp only [routeLabels,h,List.mem_cons] at hm
        rcases hm with he | ht
        · subst k
          exact ⟨x,by simp,y,by simp,h⟩
        · obtain ⟨a,ma,b,mb,c⟩ := ih ht
          exact ⟨a,List.mem_cons_of_mem _ ma,b,List.mem_cons_of_mem _ mb,c⟩

theorem labels_nodup {D : Nat} {tag : V → V → Option (Fin D)}
    (determinate : ∀ {a b x y j}, tag a b = some j → tag x y = some j → (a=x ∧ b=y) ∨ (a=y ∧ b=x))
    {p : List V} (nd : p.Nodup) : (routeLabels tag p).Nodup := by
  induction p with
  | nil => simp [routeLabels]
  | cons x q ih =>
    cases q with
    | nil => simp [routeLabels]
    | cons y q =>
      obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
      cases h : tag x y with
      | none => simpa [routeLabels,h] using ih nt
      | some j =>
        simp only [routeLabels,h,List.nodup_cons]
        refine ⟨?_,ih nt⟩
        intro hm
        obtain ⟨a,ma,b,mb,c⟩ := labelVertices hm
        rcases determinate h c with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact nx ma
        · exact nx mb

theorem labels_cons_length {D : Nat} (tag : V → V → Option (Fin D)) (x y : V) (q : List V) :
    (routeLabels tag (x::y::q)).length =
      labelBit tag x y + (routeLabels tag (y::q)).length := by
  cases h : tag x y <;> simp [routeLabels,labelBit,h,Nat.add_comm]

theorem high_cons_length (high : V → Bool) (x : V) (p : List V) :
    ((x::p).filter high).length = highBit high x + (p.filter high).length := by
  cases h : high x <;> simp [highBit,h,Nat.add_comm]

theorem route_balance {D : Nat} {tag : V → V → Option (Fin D)} {high : V → Bool}
    (loc : ∀ {x y}, R x y → 1 ≤ highBit high x + highBit high y + labelBit tag x y)
    {p : List V} {x y : V} (c : chain R (x::p)) (last : (x::p).getLast? = some y) :
    (x::p).length + highBit high x + highBit high y ≤
      2*((x::p).filter high).length + 1 + (routeLabels tag (x::p)).length := by
  induction p generalizing x y with
  | nil =>
    simp at last
    subst y
    cases hx : high x <;> simp [hx,highBit,routeLabels]
  | cons z q ih =>
    have h := ih c.2 (by simpa using last)
    have H := loc c.1
    simp only [high_cons_length,labels_cons_length,List.length_cons] at h ⊢
    omega

theorem length_le_high_and_labels [BEq V] [LawfulBEq V]
    {D : Nat} {tag : V → V → Option (Fin D)} {high : V → Bool}
    (determinate : ∀ {a b x y j}, tag a b = some j → tag x y = some j → (a=x ∧ b=y) ∨ (a=y ∧ b=x))
    (loc : ∀ {x y}, R x y → 1 ≤ highBit high x + highBit high y + labelBit tag x y)
    {xs : List V} (xn : xs.Nodup) (covers : ∀ x, high x → x ∈ xs)
    {ell : Nat} {u v : V} (hu : high u) (route : longPath R ell u v) :
    ell ≤ 2*xs.length + D := by
  obtain ⟨p,nd,ch,hs,he,len⟩ := route
  cases p with
  | nil => cases hs
  | cons a q =>
    simp at hs
    subst a
    have H := route_balance loc ch he
    have m := EdgeLists.subLength ((nd : (u::q).Nodup).filter high) xn
      (fun {x} hm => covers x (List.mem_filter.mp hm).2)
    have d := EdgeLists.subLength (labels_nodup determinate nd) (Alternating.enum_nodup D)
      (fun {j} _ => Alternating.enum_mem j)
    simp only [Alternating.enum_length] at d
    change (routeLabels tag (u::q)).length ≤ D at d
    have ub : highBit high u = 1 := by simp [highBit,hu]
    omega

theorem charge_from_route [BEq V] [LawfulBEq V]
    {D : Nat} {tag : V → V → Option (Fin D)} {high : V → Bool}
    (determinate : ∀ {a b x y j}, tag a b = some j → tag x y = some j → (a=x ∧ b=y) ∨ (a=y ∧ b=x))
    (loc : ∀ {x y}, R x y → 1 ≤ highBit high x + highBit high y + labelBit tag x y)
    {xs : List V} (xn : xs.Nodup) (covers : ∀ x, high x → x ∈ xs)
    {ell : Nat} {u v : V} (hu : high u) (route : longPath R ell u v)
    {rank simpleRank branch serial parallel : Nat}
    (rk : rank = simpleRank+parallel)
    (hi : xs.length = branch+serial)
    (handshake : branch+2 ≤ 2*simpleRank)
    (charged : D + 2*serial ≤ 4*parallel) :
    (ell+3)/4+1 ≤ rank := by
  apply QuarterBudget.universal_excess rk handshake charged
  simpa [hi] using length_le_high_and_labels determinate loc xn covers hu route

#print axioms length_le_high_and_labels
#print axioms charge_from_route
end LowerPath
end LongCyclePartite