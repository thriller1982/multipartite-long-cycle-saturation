import LowerBadFinish

namespace LongCyclePartite
namespace LowerPath

section Incidences
variable {V : Type} [BEq V] [LawfulBEq V]

def otherEnd (x : V) (e : V×V) : Option V :=
  if x==e.1 then some e.2 else if x==e.2 then some e.1 else none

def neighborsIn (xs : List (V×V)) (x : V) : List V := xs.filterMap (otherEnd x)

theorem otherEnd_pair {x y : V} {e : V×V} :
    otherEnd x e=some y → e=(x,y) ∨ e=(y,x) := by
  obtain ⟨a,b⟩ := e
  intro h
  by_cases hx : x=a
  · subst a
    have e : b=y := by simpa [otherEnd] using h
    exact Or.inl (by rw [e])
  · by_cases hb : x=b
    · subst b
      have e : a=y := by simpa [otherEnd,hx] using h
      exact Or.inr (by rw [e])
    · simp [otherEnd,hx,hb] at h

theorem mem_neighborsIn {E : List (V×V)} {x y : V} :
    y∈neighborsIn E x ↔ (x,y)∈E ∨ (y,x)∈E := by
  constructor
  · intro hm
    obtain ⟨e,em,ok⟩ := List.mem_filterMap.mp hm
    rcases otherEnd_pair ok with rfl|rfl
    · exact Or.inl em
    · exact Or.inr em
  · intro h
    apply List.mem_filterMap.mpr
    rcases h with l|r
    · exact ⟨(x,y),l,by simp [otherEnd]⟩
    · refine ⟨(y,x),r,?_⟩
      by_cases he : x=y
      · subst y
        simp [otherEnd]
      · simp [otherEnd,he]

theorem neighborsIn_nodup {E : List (V×V)} (nd : E.Nodup)
    (oriented : ∀ a b, (a,b)∈E → (b,a)∉E) (x : V) :
    (neighborsIn E x).Nodup := by
  induction E with
  | nil => simp [neighborsIn]
  | cons e t ih =>
    obtain ⟨ne,nt⟩ := List.nodup_cons.mp nd
    have ot : ∀ a b, (a,b)∈t → (b,a)∉t :=
      fun a b h g => oriented a b (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ g)
    have rest := ih nt ot
    change (List.filterMap (otherEnd x) (e::t)).Nodup
    cases ea : otherEnd x e with
    | none => simpa [List.filterMap_cons,ea] using rest
    | some y =>
      have yNot : y ∉ neighborsIn t x := by
        intro m
        rcases otherEnd_pair ea with rfl|rfl <;>
          rcases mem_neighborsIn.mp m with l|r
        · exact ne l
        · exact oriented x y (by simp) (List.mem_cons_of_mem _ r)
        · exact oriented y x (by simp) (List.mem_cons_of_mem _ l)
        · exact ne r
      rw [List.filterMap_cons,ea]
      change (y::neighborsIn t x).Nodup
      exact List.nodup_cons.mpr ⟨yNot,rest⟩

theorem degree_eq_neighborsIn {E : List (V×V)} (noLoop : ∀ e∈E, e.1≠e.2) (x : V) :
    degreeAt E x = (neighborsIn E x).length := by
  induction E with
  | nil => rfl
  | cons e t ih =>
    have reg : ∀ f∈t, f.1≠f.2 := fun f m => noLoop f (List.mem_cons_of_mem _ m)
    have en := noLoop e (by simp)
    obtain ⟨a,b⟩ := e
    have step : degreeAt ((a,b)::t) x=hit x a+hit x b+degreeAt t x := rfl
    rw [step,ih reg]
    change hit x a+hit x b+(List.filterMap (otherEnd x) t).length =
      (List.filterMap (otherEnd x) ((a,b)::t)).length
    by_cases h : x=a
    · subst a
      simp [hit,otherEnd,en,Nat.add_comm]
    · by_cases hh : x=b
      · subst b
        simp [hit,otherEnd,h,Nat.add_comm]
      · simp [hit,otherEnd,h,hh]

theorem degree_low_exact {R : V → V → Prop} {E : List (V×V)}
    (nd : E.Nodup) (o : ∀ a b, (a,b)∈E → (b,a)∉E)
    (nr : ∀ e∈E,e.1≠e.2) (complete : ∀ x y, R x y ↔ (x,y)∈E ∨ (y,x)∈E)
    {x : V} (lo : LowAt R x) : degreeAt E x=2 := by
  obtain ⟨a,b,ea,eb,no,cap⟩ := lo
  rw [degree_eq_neighborsIn nr]
  have aa := mem_neighborsIn.mpr ((complete x a).mp ea)
  have bb := mem_neighborsIn.mpr ((complete x b).mp eb)
  have atLeast := two_members_length (neighborsIn_nodup nd o x) aa bb no
  have atMost := sub_length_left_nodup (neighborsIn_nodup nd o x) (r:=[a,b]) (fun {y} ym => by
    exact (by simpa using cap y ((complete x y).mpr (mem_neighborsIn.mp ym))))
  simp at atMost
  omega

end Incidences

#print axioms neighborsIn_nodup
#print axioms degree_eq_neighborsIn
#print axioms degree_low_exact
end LowerPath
end LongCyclePartite