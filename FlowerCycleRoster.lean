import FlowerCycleEdges

namespace LongCyclePartite.FlowerBase.CycleCut
open LowerPath (degreeAt neighborsIn neighborsIn_nodup mem_neighborsIn degree_eq_neighborsIn
  sub_length_left_nodup)

variable {V : Type} [BEq V] [LawfulBEq V]

def uses (E : List (V×V)) (x y : V) : Bool := E.contains (x,y) || E.contains (y,x)

theorem uses_iff {E : List (V×V)} {x y : V} :
    uses E x y=true ↔ (x,y)∈E ∨ (y,x)∈E := by simp [uses]

theorem uses_symm (E : List (V×V)) (x y : V) :
    uses E x y=uses E y x := by simp [uses,Bool.or_comm]

theorem degree_roster {E : List (V×V)} (ed : E.Nodup)
    (oriented : ∀ x y, (x,y)∈E → (y,x)∉E)
    {x : V} {N : List V} (nn : N.Nodup) (incl : ∀ y, uses E x y=true → y∈N) :
    degreeAt E x=(N.filter (uses E x)).length := by
  let L := neighborsIn E x
  let M := N.filter (uses E x)
  have ln : L.Nodup := neighborsIn_nodup ed oriented x
  have mn : M.Nodup := nn.filter _
  have mem {y : V} : y∈L ↔ y∈M := by
    constructor
    · intro h
      have p := uses_iff.mpr (mem_neighborsIn.mp h)
      exact List.mem_filter.mpr ⟨incl y p,p⟩
    · intro h
      exact mem_neighborsIn.mpr (uses_iff.mp (List.mem_filter.mp h).2)
  have eq := Nat.le_antisymm (sub_length_left_nodup ln (fun {x} h => mem.mp h))
    (sub_length_left_nodup mn (fun {x} h => mem.mpr h))
  have noLoop : ∀ e∈E,e.1≠e.2 := by
    rintro ⟨x,y⟩ m he
    change x=y at he
    subst y
    exact oriented x x m m
  rw [degree_eq_neighborsIn noLoop]
  exact eq

theorem covers_all {n : Nat} {p : List (Fin n)} (nd : p.Nodup) (lo : n≤p.length)
    (x : Fin n) : x∈p := by
  classical
  by_cases yes : x∈p
  · exact yes
  exfalso
  have no := yes
  have incl : ∀ {y}, y∈p → y∈(Alternating.enum n).erase x := by
    intro y ym
    have ne : y≠x := fun h => no (h ▸ ym)
    exact (List.mem_erase_of_ne ne).mpr (Alternating.enum_mem y)
  have bound := sub_length_left_nodup nd @incl
  rw [List.length_erase_of_mem (Alternating.enum_mem x),Alternating.enum_length] at bound
  have old := x.isLt
  omega

theorem used_is_model {m : Nat} {p : List (Fin (4*m))} {a b : Fin (4*m)}
    (c : chain (modelAdj m) p) (e : modelAdj m b a) {x y : Fin (4*m)}
    (h : uses (edges p a b) x y=true) : modelAdj m x y := by
  have child {x y : Fin (4*m)} (g : (x,y)∈edges p a b) : modelAdj m x y := by
    rcases List.mem_cons.mp g with f|f
    · have eq₁ : x=b := congrArg Prod.fst f
      have eq₂ : y=a := congrArg Prod.snd f
      subst x; subst y
      exact e
    · exact InsertPath.steps_chain c f
  rcases uses_iff.mp h with h|h
  · exact child h
  · exact adjacent_model_symm (child h)

omit [BEq V] [LawfulBEq V] in
theorem monochromatic_word {T : Type} (paint : V→T) {p : List V}
    (c : ∀ e∈InsertPath.steps p, paint e.1=paint e.2) : ∀ x∈p, ∀ y∈p, paint x=paint y := by
  induction p with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      intro x xm y ym
      simp only [List.mem_singleton] at xm ym
      rw [xm,ym]
    | cons b t =>
      have ab : paint a=paint b := c (a,b) (by simp [InsertPath.steps])
      have tail := ih (fun e em => c e (List.mem_cons_of_mem _ em))
      intro x xm y ym
      rcases List.mem_cons.mp xm with rfl|u <;> rcases List.mem_cons.mp ym with rfl|v
      · rfl
      · exact ab.trans (tail b (by simp) y v)
      · exact (tail x u b (by simp)).trans ab.symm
      · exact tail x u y v

theorem no_closed_hamilton_coloring {m : Nat} {T : Type} (paint : Fin (4*m)→T)
    {p : List (Fin (4*m))} {a b x y : Fin (4*m)} (nd : p.Nodup) (lo : 4*m≤p.length)
    (h : ∀ u v, uses (edges p a b) u v=true → paint u=paint v) (bad : paint x≠paint y) : False := by
  apply bad
  exact monochromatic_word paint (fun e em => uses_iff.mpr (Or.inl (List.mem_cons_of_mem _ em)) |> h e.1 e.2)
    x (covers_all nd lo x) y (covers_all nd lo y)

#print axioms degree_roster
#print axioms no_closed_hamilton_coloring
end LongCyclePartite.FlowerBase.CycleCut
