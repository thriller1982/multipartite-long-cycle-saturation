import LowerThreadFrames

namespace LongCyclePartite
namespace LowerPath

def incidentTo {V : Type} (x y : V) (f : ThreadEnds V) : Prop :=
  (x=f.a ∧ y=f.nearA) ∨ (x=f.b ∧ y=f.nearB)

def emit {V : Type} [BEq V] (x : V) (f : ThreadEnds V) : Option V :=
  if x==f.a then some f.nearA else if x==f.b then some f.nearB else none

theorem emit_iff {V : Type} [BEq V] [LawfulBEq V] {x y : V} {f : ThreadEnds V}
    (ne : f.a≠f.b) : emit x f=some y ↔ incidentTo x y f := by
  by_cases a : x=f.a
  · subst x
    simp [emit,incidentTo,ne]
    exact ⟨Eq.symm,Eq.symm⟩
  · by_cases b : x=f.b
    · subst x
      simp [emit,incidentTo,Ne.symm ne]
      exact ⟨Eq.symm,Eq.symm⟩
    · simp [emit,incidentTo,a,b]

section Fiber
variable {V J : Type} [BEq V] [LawfulBEq V]

def emittedNeighbors (ts : List J) (get : J → ThreadEnds V) (x : V) : List V :=
  ts.filterMap (fun j => emit x (get j))

theorem emitted_nodup {ts : List J} (nd : ts.Nodup) {get : J → ThreadEnds V} (x : V)
    (inj : ∀ i∈ts, ∀ j∈ts, ∀ y, emit x (get i)=some y → emit x (get j)=some y → i=j) :
    (emittedNeighbors ts get x).Nodup := by
  induction ts with
  | nil => simp [emittedNeighbors]
  | cons a t ih =>
    obtain ⟨nm,nt⟩ := List.nodup_cons.mp nd
    have d := ih nt (fun i him j hjm y h g =>
      inj i (List.mem_cons_of_mem _ him) j (List.mem_cons_of_mem _ hjm) y h g)
    cases e : emit x (get a) with
    | none => simpa [emittedNeighbors,List.filterMap_cons,e] using d
    | some y =>
      have ym : y∉emittedNeighbors t get x := by
        intro h
        obtain ⟨j,jm,eq⟩ := List.mem_filterMap.mp h
        have gg := inj a (by simp) j (List.mem_cons_of_mem _ jm) y e eq
        exact nm (gg.symm ▸ jm)
      simpa [emittedNeighbors,List.filterMap_cons,e] using
        (List.nodup_cons.mpr ⟨ym,d⟩ : (y::emittedNeighbors t get x).Nodup)

theorem emitted_length_degree {ts : List J} (get : J → ThreadEnds V) (x : V)
    (ne : ∀ j∈ts, (get j).a≠(get j).b) :
    (emittedNeighbors ts get x).length = degreeAt (ts.map (ThreadEnds.pair ∘ get)) x := by
  induction ts with
  | nil => rfl
  | cons a t ih =>
    have h := ih (fun i m => ne i (List.mem_cons_of_mem _ m))
    have step : degreeAt ((a::t).map (ThreadEnds.pair ∘ get)) x =
        hit x (get a).a+hit x (get a).b+degreeAt (t.map (ThreadEnds.pair ∘ get)) x := rfl
    rw [step,←h]
    by_cases fa : x=(get a).a
    · have nb : x≠(get a).b := fun g => ne a (by simp) (fa.symm.trans g)
      have aa : (x==(get a).a)=true := by simpa using fa
      have bb : (x==(get a).b)=false := by simpa using nb
      simp [emittedNeighbors,List.filterMap_cons,emit,hit,aa,bb,Nat.add_comm]
    · have aa : (x==(get a).a)=false := by simpa using fa
      by_cases fb : x=(get a).b
      · have bb : (x==(get a).b)=true := by simpa using fb
        simp [emittedNeighbors,List.filterMap_cons,emit,hit,aa,bb,Nat.add_comm]
      · have bb : (x==(get a).b)=false := by simpa using fb
        simp [emittedNeighbors,List.filterMap_cons,emit,hit,aa,bb]

theorem incidence_accounting {ts : List J} (tn : ts.Nodup) {get : J → ThreadEnds V}
    (x : V) {E : List (V×V)} (en : E.Nodup)
    (orE : ∀ a b, (a,b)∈E → (b,a)∉E)
    (irE : ∀ e∈E, e.1≠e.2)
    (ne : ∀ j∈ts, (get j).a≠(get j).b)
    (inj : ∀ i∈ts, ∀ j∈ts, ∀ y, incidentTo x y (get i) → incidentTo x y (get j) → i=j)
    (cover : ∀ y, ((x,y)∈E ∨ (y,x)∈E) ↔ ∃ j∈ts, incidentTo x y (get j)) :
    degreeAt (ts.map (ThreadEnds.pair ∘ get)) x = degreeAt E x := by
  have nT := emitted_nodup tn x (fun i im j jm y a b =>
    inj i im j jm y ((emit_iff (ne i im)).mp a) ((emit_iff (ne j jm)).mp b))
  have nE := neighborsIn_nodup en orE x
  have m : ∀ y, y∈emittedNeighbors ts get x ↔ y∈neighborsIn E x := by
    intro y
    rw [mem_neighborsIn,cover]
    constructor
    · intro t
      obtain ⟨j,jm,h⟩ := List.mem_filterMap.mp t
      exact ⟨j,jm,(emit_iff (ne j jm)).mp h⟩
    · rintro ⟨j,jm,h⟩
      exact List.mem_filterMap.mpr ⟨j,jm,(emit_iff (ne j jm)).mpr h⟩
  have eq := Nat.le_antisymm (sub_length_left_nodup nT (fun {y} h => (m y).mp h))
    (sub_length_left_nodup nE (fun {y} h => (m y).mpr h))
  rw [←emitted_length_degree get x ne,degree_eq_neighborsIn irE]
  exact eq

end Fiber

inductive Origin {V : Type} (R : V → V → Prop) (x y : V) : ThreadKey V → Prop
  | direct {e} : ¬ LowAt R y → EdgeEq x y e → Origin R x y (.direct e)
  | singleton : LowAt R y → (∀ w, R y w → ¬ LowAt R w) → Origin R x y (.singleton y)
  | double {e} : LowAt R y → (∃ w, LowAt R w ∧ R y w ∧ EdgeEq y w e) → Origin R x y (.double e)

theorem incident_origin {V : Type} {R : V → V → Prop} {j : ThreadKey V} {f : ThreadEnds V}
    (sym : ∀ {a b}, R a b → R b a) (ok : LocalThread R j f)
    {x y : V} (hit : incidentTo x y f) : Origin R x y j := by
  cases ok with
  | direct e ne ha hb =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .direct hb (Or.inl ⟨rfl,rfl⟩)
    · exact .direct ha (Or.inr ⟨rfl,rfl⟩)
  | @singleton a b z ea eb eq lo ha hb d =>
    have no : ∀ w, R z w → ¬LowAt R w := by
      intro w e
      rcases d.2 w e with rfl|rfl
      · exact ha
      · exact hb
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .singleton lo no
    · exact .singleton lo no
  | double za zw wb ne lz lw ha hb dz dw sh =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .double lz ⟨_,lw,zw,Or.inl ⟨rfl,rfl⟩⟩
    · exact .double lw ⟨_,lz,sym zw,Or.inr ⟨rfl,rfl⟩⟩

private theorem edgeEq_one_of {V : Type}
    {x y : V} {e f : V×V} (a : EdgeEq x y e) (b : EdgeEq x y f) :
    e=f ∨ (e.1,e.2)=(f.2,f.1) := by
  rcases a with ⟨h,g⟩|⟨h,g⟩ <;> rcases b with ⟨i,j⟩|⟨i,j⟩
  · exact Or.inl (Prod.ext (h.symm.trans i) (g.symm.trans j))
  · exact Or.inr (Prod.ext (h.symm.trans i) (g.symm.trans j))
  · exact Or.inr (Prod.ext (g.symm.trans j) (h.symm.trans i))
  · exact Or.inl (Prod.ext (g.symm.trans j) (h.symm.trans i))

theorem origins_unique {V : Type} {R : V → V → Prop} {x y : V} {i j : ThreadKey V}
    (a : Origin R x y i) (b : Origin R x y j)
    (direct_oriented : ∀ {e f}, i=.direct e → j=.direct f → (e.1,e.2)≠(f.2,f.1))
    (double_oriented : ∀ {e f}, i=.double e → j=.double f → (e.1,e.2)≠(f.2,f.1))
    (matchLow : ∀ {z w}, LowAt R y → LowAt R z → LowAt R w → R y z → R y w → z=w) : i=j := by
  cases a with
  | direct hi a =>
    cases b with
    | direct _ b =>
      rcases edgeEq_one_of a b with h|h
      · rw [h]
      · exact False.elim (direct_oriented rfl rfl h)
    | singleton lo _ => exact False.elim (hi lo)
    | double lo _ => exact False.elim (hi lo)
  | singleton lo nf =>
    cases b with
    | direct hi _ => exact False.elim (hi lo)
    | singleton _ _ => rfl
    | double _ h =>
      obtain ⟨w,l,ew,_⟩ := h
      exact False.elim (nf w ew l)
  | double lo h =>
    obtain ⟨w,lw,ew,aw⟩ := h
    cases b with
    | direct hi _ => exact False.elim (hi lo)
    | singleton _ no => exact False.elim (no w ew lw)
    | double _ h =>
      obtain ⟨z,lz,ez,bz⟩ := h
      have ex := matchLow lo lw lz ew ez
      subst z
      rcases edgeEq_one_of aw bz with h|h
      · rw [h]
      · exact False.elim (double_oriented rfl rfl h)

#print axioms incidence_accounting
#print axioms incident_origin
#print axioms origins_unique
end LowerPath
end LongCyclePartite