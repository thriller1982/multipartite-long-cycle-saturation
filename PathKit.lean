import SaturationBridge
namespace LongCyclePartite
variable {V W : Type} {adj : V → V → Prop}

theorem chain_map (f : V → W) {R : W → W → Prop}
    (edge : ∀ {x y}, adj x y → R (f x) (f y)) :
    ∀ p : List V, chain adj p → chain R (p.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: y :: p, h => ⟨edge h.1, chain_map f edge (y :: p) h.2⟩

theorem chain_append_one {p : List V} {u z : V}
    (hc : chain adj p) (last : p.getLast? = some u) (edge : adj u z) :
    chain adj (p ++ [z]) := by
  induction p with
  | nil => cases last
  | cons a t ih =>
    cases t with
    | nil =>
      simp at last
      subst u
      exact ⟨edge, trivial⟩
    | cons b t =>
      exact ⟨hc.1, ih hc.2 (by simpa using last)⟩

theorem chain_reverse (sym : ∀ {x y}, adj x y → adj y x) :
    ∀ p : List V, chain adj p → chain adj p.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: p, hc => by
    rw [List.reverse_cons]
    apply chain_append_one (u:=b) (chain_reverse sym (b::p) hc.2)
    · simp [List.getLast?_reverse]
    · exact sym hc.1

theorem path_reverse {ell : Nat} {x y : V}
    (sym : ∀ {x y}, adj x y → adj y x) (p : longPath adj ell x y) :
    longPath adj ell y x := by
  obtain ⟨w,nd,hw,first,last,len⟩ := p
  refine ⟨w.reverse, ?_, chain_reverse sym w hw, ?_, ?_, by simpa⟩
  · exact (List.pairwise_reverse.mpr (nd.imp Ne.symm))
  · simpa [List.head?_reverse] using last
  · simpa [List.getLast?_reverse] using first

theorem path_weaken {ell m : Nat} {x y : V}
    (h : m ≤ ell) (p : longPath adj ell x y) : longPath adj m x y := by
  obtain ⟨w,nd,c,first,last,len⟩ := p
  exact ⟨w,nd,c,first,last,Nat.le_trans h len⟩

theorem getLast_mem {p : List V} {x : V} (h : p.getLast? = some x) : x ∈ p := by
  obtain ⟨q,hq⟩ := List.getLast?_eq_some_iff.mp h
  simp [hq]

theorem chain_prepend {p : List V} {x y : V}
    (hc : chain adj p) (first : p.head? = some y) (edge : adj x y) :
    chain adj (x :: p) := by
  cases p with
  | nil => cases first
  | cons a p =>
    simp at first
    subst a
    exact ⟨edge,hc⟩

private theorem tail_neighbors (sym : ∀ {x y}, adj x y → adj y x)
    {p : List V} {x y a b : V}
    (nd : p.Nodup) (ch : chain adj p)
    (first : p.head? = some a) (last : p.getLast? = some b)
    (e1 : adj x a) (e2 : adj b y)
    (xn : x ∉ p) (yn : y ∉ p) (distinct : p.length = 1 → x ≠ y) :
    ∀ z ∈ p, ∃ l r, adj z l ∧ adj z r ∧ l ≠ r := by
  induction p generalizing x y a b with
  | nil => cases first
  | cons c p ih =>
    simp at first
    subst a
    intro z hz
    cases p with
    | nil =>
      simp at last hz
      subst b
      subst z
      exact ⟨x,y,sym e1,e2,distinct rfl⟩
    | cons d p =>
      have hn := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hz with he|hm
      · subst z
        refine ⟨x,d,sym e1,ch.1,?_⟩
        intro e
        apply xn
        simp [e]
      · apply ih hn.2 ch.2 rfl (by simpa using last) ch.1 e2 hn.1
          (fun m => yn (List.mem_cons_of_mem _ m)) _ z hm
        intro _ e
        apply yn
        simp [← e]

theorem cycle_vertices_two (sym : ∀ {x y}, adj x y → adj y x)
    {p : List V} {x y : V} (nd : p.Nodup) (ch : chain adj p)
    (first : p.head? = some x) (last : p.getLast? = some y)
    (close : adj y x) (size : 3 ≤ p.length) :
    ∀ z ∈ p, ∃ l r, adj z l ∧ adj z r ∧ l ≠ r := by
  cases p with
  | nil => cases first
  | cons a q =>
    simp at first
    subst a
    cases q with
    | nil => simp at size
    | cons b r =>
      cases r with
      | nil => simp at size
      | cons c rs =>
        have nz := List.nodup_cons.mp nd
        intro z hz
        rcases List.mem_cons.mp hz with e|m
        · subst z
          have lm : y ∈ c :: rs := getLast_mem (by simpa using last)
          refine ⟨b,y,ch.1,sym close,?_⟩
          intro eq
          exact (List.nodup_cons.mp nz.2).1 (eq ▸ lm)
        · exact tail_neighbors sym nz.2 ch.2 rfl (by simpa using last) ch.1 close
            nz.1 nz.1 (by simp) z m

#print axioms cycle_vertices_two
#print axioms path_reverse
end LongCyclePartite

