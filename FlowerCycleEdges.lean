import FlowerCycleParity

namespace LongCyclePartite.FlowerBase

namespace CycleCut
open LowerPath (degreeAt hit sum_hit_present)

variable {V : Type} [BEq V] [LawfulBEq V]

def edges (p : List V) (a b : V) : List (V×V) := (b,a)::InsertPath.steps p

omit [BEq V] [LawfulBEq V] in
private theorem last_not_source {p : List V} {b : V} (nd : p.Nodup) (t : p.getLast?=some b) :
    ∀ {e}, e∈InsertPath.steps p → e.1≠b := by
  induction p with
  | nil => intro e em; cases em
  | cons x q ih =>
    cases q with
    | nil => intro e em; cases em
    | cons y q =>
      intro e em eq
      rcases List.mem_cons.mp em with rfl|em
      · change x=b at eq
        exact (List.nodup_cons.mp nd).1 (eq.symm ▸ getLast_mem (p:=y::q) (by simpa using t))
      · exact ih (List.nodup_cons.mp nd).2 (by simpa using t) em eq

omit [BEq V] [LawfulBEq V] in
theorem direct_first_last_not_step {p : List V} {a b : V} (nd : p.Nodup) (lo : 3≤p.length)
    (h : p.head?=some a) (t : p.getLast?=some b) : (a,b)∉InsertPath.steps p := by
  intro m
  cases p with
  | nil => cases m
  | cons x q =>
    have xh : x=a := Option.some.inj h
    subst x
    cases q with
    | nil => cases m
    | cons y q =>
      have no := (List.nodup_cons.mp nd).1
      rcases List.mem_cons.mp m with eq|m
      · have eq : b=y := congrArg Prod.snd eq
        subst y
        cases q with
        | nil => simp at lo
        | cons z q =>
          have last : (z::q).getLast?=some b := by simpa using t
          exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (getLast_mem last)
      · exact no (InsertPath.steps_endpoints m).1

omit [BEq V] [LawfulBEq V] in
theorem ends_ne {p : List V} {a b : V} (nd : p.Nodup) (lo : 3≤p.length)
    (h : p.head?=some a) (t : p.getLast?=some b) : a≠b := by
  intro eq
  subst b
  cases p with
  | nil => cases h
  | cons x q =>
    have eq : x=a := Option.some.inj h
    subst x
    cases q with
    | nil => simp at lo
    | cons y q =>
      exact (List.nodup_cons.mp nd).1 (getLast_mem (p:=y::q) (by simpa using t))

theorem edges_nodup {p : List V} {a b : V} (nd : p.Nodup)
    (t : p.getLast?=some b) : (edges p a b).Nodup :=
  List.nodup_cons.mpr ⟨fun m => last_not_source nd t m rfl,InsertPath.steps_nodup nd⟩

theorem edges_oriented {p : List V} {a b : V} (nd : p.Nodup) (lo : 3≤p.length)
    (h : p.head?=some a) (t : p.getLast?=some b) : ∀ x y, (x,y)∈edges p a b → (y,x)∉edges p a b := by
  intro x y g e
  rcases List.mem_cons.mp g with f|g <;> rcases List.mem_cons.mp e with w|e
  · have xB : x=b := congrArg Prod.fst f
    have xA : x=a := congrArg Prod.snd w
    exact ends_ne nd lo h t (xA.symm.trans xB)
  · have xB : x=b := congrArg Prod.fst f
    have yA : y=a := congrArg Prod.snd f
    subst x; subst y
    exact direct_first_last_not_step nd lo h t e
  · have yB : y=b := congrArg Prod.fst w
    have xA : x=a := congrArg Prod.snd w
    subst x; subst y
    exact direct_first_last_not_step nd lo h t g
  · exact InsertPath.steps_oriented nd x y g e

theorem cycle_edge_degree {p : List V} {a b x : V} (nd : p.Nodup)
    (h : p.head?=some a) (t : p.getLast?=some b) (xm : x∈p) :
    degreeAt (edges p a b) x=2 := by
  have v := InsertPath.degree_plus_ends (x:=x) h t
  rw [sum_hit_present nd xm] at v
  change hit x b+hit x a+degreeAt (InsertPath.steps p) x=2
  omega

#print axioms edges_oriented
#print axioms cycle_edge_degree
end CycleCut
end LongCyclePartite.FlowerBase
