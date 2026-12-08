import LowerSmallBlocks

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem first_edge_of_walk {ok : V → Prop} {x y : V}
    (walk : WalkOn R ok x y) (ne : x≠y) : ∃ z, R x z ∧ ok z := by
  obtain ⟨p,c,hs,he,al⟩ := walk
  cases p with
  | nil => cases hs
  | cons a r =>
    simp at hs
    subst a
    cases r with
    | nil => exact False.elim (ne (Option.some.inj he))
    | cons z r => exact ⟨z,c.1,al z (by simp)⟩

theorem robust_path_between {ok : V → Prop} {a b d : V}
    (rob : Robust R ok) (aIn : ok a) (bIn : ok b) (ad : a≠d) (bd : b≠d) :
    WalkOn R ok a b :=
  walk_mono (rob d a b aIn bIn ad bd) (fun _ h => h.1)

theorem at_least_two_neighbors {ok : V → Prop}
    (rob : Robust R ok) (nonloop : ∀ {x y}, R x y → x≠y)
    {u a b : V} (ui : ok u) (ai : ok a) (bi : ok b) (ua : u≠a) (ub : u≠b) (ab : a≠b) :
    ∃ x y, ok x ∧ ok y ∧ R u x ∧ R u y ∧ x≠y := by
  obtain ⟨x,xe,xok,xna⟩ : ∃ x, R u x ∧ ok x ∧ x≠a := by
    exact first_edge_of_walk (rob a u b ui bi ua ab.symm) ub
  obtain ⟨y,ye,yok,ynx⟩ : ∃ y, R u y ∧ ok y ∧ y≠x := by
    exact first_edge_of_walk (rob x u a ui ai (nonloop xe) xna.symm) ua
  exact ⟨x,y,xok,yok,xe,ye,ynx.symm⟩

theorem bridge_contact_captures_tail {ok : V → Prop} (sym : ∀ {x y}, R x y → R y x)
    (max : MaximalRobust R ok)
    {h a y z : V} {p : List V} (hi : ¬ok h) (ai : ok a) (yi : ok y)
    (edge : Bridge R h a)
    (pn : (h::z::p).Nodup) (chainP : chain R (h::z::p))
    (last : (h::z::p).getLast? = some y) :
    z=a ∧ ∀ u ∈ z::p, ok u := by
  have za : z=a := by
    apply Classical.byContradiction
    intro nz
    have nhz : z≠h := fun e => (List.nodup_cons.mp pn).1 (by simp [e])
    have cut : chain (CutEdge R h a) (h::z::p) :=
      ⟨⟨chainP.1,fun e => nz e.2,fun e => nhz e.2⟩,
        chain_avoids_edge _ chainP.2 (List.nodup_cons.mp pn).1⟩
    have ha : a≠h := fun e => hi (e ▸ ai)
    have hy : y≠h := fun e => hi (e ▸ yi)
    have W1 : WalkOn (CutEdge R h a) (fun _ => True) h y :=
      ⟨h::z::p,cut,rfl,last,fun _ _ => trivial⟩
    have W2 : WalkOn (CutEdge R h a) (fun _ => True) y a :=
      walk_avoid_cut_left (walk_mono (max.1 h y a yi ai hy ha) (fun _ ok => ok.2))
    exact edge.2 (walk_trans W1 W2)
  subst z
  have end2 : (a::p).getLast? = some y := by simpa using last
  exact ⟨rfl,maximal_robust_contains_path sym max (List.nodup_cons.mp pn).2
    chainP.2 rfl end2 ai yi⟩

theorem contact_block_size {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell)
    {inside : Vertex k n → Prop} (max : MaximalRobust G.adj inside)
    {vs : List (Vertex k n)} (nd : vs.Nodup) (all : ∀ x, inside x → x∈vs)
    {h a x y : Vertex k n}
    (hi : ¬inside h) (ai : inside a)
    (edge : Bridge G.adj h a)
    (xi : inside x) (yi : inside y) (xa : x≠a) (ya : y≠a) (xy : x≠y)
    (large : 4≤ell) :
    ell ≤ vs.length+1 := by
  obtain ⟨z,ze,zi,zna⟩ : ∃ z, G.adj x z ∧ inside z ∧ z≠a :=
    first_edge_of_walk (max.1 a x y xi yi xa ya) xy
  have target : ∃ w, inside w ∧ w≠a ∧ h.1≠w.1 := by
    by_cases h1 : h.1=x.1
    · exact ⟨z,zi,zna,fun e => G.partite ze (h1.symm.trans e)⟩
    · exact ⟨x,xi,xa,h1⟩
  obtain ⟨v,vi,va,hv⟩ := target
  have no : ¬G.adj h v := by
    intro e
    have w0 : WalkOn (CutEdge G.adj h a) (fun _ => True) h v :=
      ⟨[h,v],⟨⟨e,fun f => va f.2,fun f => G.partite edge.1 (congrArg Prod.fst f.1)⟩,trivial⟩,
        rfl,rfl,fun _ _ => trivial⟩
    have w1 := walk_avoid_cut_left (x:=h) (y:=a)
      (walk_mono (max.1 h v a vi ai (fun hv => hi (hv ▸ vi)) (fun ha => hi (ha ▸ ai))) (fun _ e => e.2))
    exact edge.2 (walk_trans w0 w1)
  obtain ⟨p,pn,cp,hs,he,len⟩ :=
    paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ hv no)
  cases p with
  | nil => cases hs
  | cons d p =>
    simp at hs
    subst d
    cases p with
    | nil => simp at len; omega
    | cons b p =>
      have cap := (bridge_contact_captures_tail G.symmetric max hi ai vi edge pn cp he).2
      have m := EdgeLists.subLength (List.nodup_cons.mp pn).2 nd
        (fun {x} xm => all x (cap x xm))
      simp only [List.length_cons] at len m
      omega

#print axioms at_least_two_neighbors
#print axioms bridge_contact_captures_tail
#print axioms contact_block_size
end LowerPath
end LongCyclePartite