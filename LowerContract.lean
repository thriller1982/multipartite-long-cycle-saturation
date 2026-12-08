import LowerActual

namespace LongCyclePartite
namespace LowerPath

def Contract {V : Type} (R : V → V → Prop) (low : V → Prop) (x y : V) : Prop :=
  ¬low x ∧ ¬low y ∧ x≠y ∧
  (R x y ∨
    (∃ z, low z ∧ R x z ∧ R z y) ∨
    (∃ z w, low z ∧ low w ∧ R x z ∧ R z w ∧ R w y))

theorem contract_symm {V : Type} {R : V → V → Prop} {low : V → Prop}
    (sym : ∀ {a b}, R a b → R b a) {x y : V} (e : Contract R low x y) :
    Contract R low y x := by
  obtain ⟨hx,hy,ne,f⟩ := e
  refine ⟨hy,hx,ne.symm,?_⟩
  rcases f with f|⟨z,lz,f,g⟩|⟨z,w,lz,lw,f,g,h⟩
  · exact Or.inl (sym f)
  · exact Or.inr (Or.inl ⟨z,lz,sym g,sym f⟩)
  · exact Or.inr (Or.inr ⟨w,z,lw,lz,sym h,sym g,sym f⟩)

private theorem side_walk {V : Type} {R : V → V → Prop} {ok : V → Prop} {x y : V}
    (hx : ok x) (hy : ok y) (e : R x y) : WalkOn R ok x y :=
  ⟨[x,y],⟨e,trivial⟩,rfl,rfl,fun a ma => by
    simp at ma
    rcases ma with rfl|rfl
    · exact hx
    · exact hy⟩

theorem contract_path {V : Type} {R : V → V → Prop} {low ok : V → Prop}
    (no3 : ∀ {a b c}, a≠c → R a b → R b c → low a → low b → low c → False)
    (p : List V) (nd : p.Nodup) (chainP : chain R p) (inside : ∀ x∈p, ok x)
    {x y : V} (hs : p.head? = some x) (he : p.getLast? = some y)
    (hx : ¬ low x) (hy : ¬ low y) :
    WalkOn (Contract R low) (fun u => ok u ∧ ¬low u) x y := by
  classical
  cases p with
  | nil => cases hs
  | cons a t =>
    have ae : a=x := Option.some.inj hs
    subst a
    have xo := inside x (by simp)
    obtain ⟨notx,nt⟩ := List.nodup_cons.mp nd
    cases t with
    | nil =>
      have e : x=y := Option.some.inj he
      subst y
      exact walk_refl ⟨xo,hx⟩
    | cons b t =>
      have xb : x≠b := fun e => notx (by simp [e])
      have inb : ∀ u∈b::t, ok u := fun u um => inside u (List.mem_cons_of_mem _ um)
      have tlast : (b::t).getLast? = some y := by simpa using he
      by_cases lb : low b
      · cases t with
        | nil =>
          have e : b=y := Option.some.inj tlast
          exact False.elim (hy (e ▸ lb))
        | cons d t =>
          have xd : x≠d := fun e => notx (by simp [e])
          have dt := (List.nodup_cons.mp nt).2
          have insd : ∀ u∈d::t, ok u := fun u um => inb u (List.mem_cons_of_mem _ um)
          have dlast : (d::t).getLast? = some y := by simpa using tlast
          by_cases ld : low d
          · cases t with
            | nil =>
              have e : d=y := Option.some.inj dlast
              exact False.elim (hy (e ▸ ld))
            | cons e t =>
              have be : b≠e :=
                fun eq => (List.nodup_cons.mp nt).1 (by simp [eq])
              have xe : x≠e := fun eq => notx (by simp [eq])
              have en := (List.nodup_cons.mp dt).2
              have ie : ∀ u∈e::t, ok u := fun u um => insd u (List.mem_cons_of_mem _ um)
              have el : (e::t).getLast? = some y := by simpa using dlast
              have ne : ¬low e := fun l => no3 be chainP.2.1 chainP.2.2.1 lb ld l
              have ed : Contract R low x e :=
                ⟨hx,ne,xe,Or.inr (Or.inr ⟨b,d,lb,ld,chainP.1,chainP.2.1,chainP.2.2.1⟩)⟩
              exact walk_trans (side_walk ⟨xo,hx⟩ ⟨ie e (by simp),ne⟩ ed)
                (contract_path @no3 (e::t) en chainP.2.2.2 ie rfl el ne hy)
          · have ed : Contract R low x d := ⟨hx,ld,xd,Or.inr (Or.inl ⟨b,lb,chainP.1,chainP.2.1⟩)⟩
            exact walk_trans (side_walk ⟨xo,hx⟩ ⟨insd d (by simp),ld⟩ ed)
              (contract_path @no3 (d::t) dt chainP.2.2 insd rfl dlast ld hy)
      · have ed : Contract R low x b := ⟨hx,lb,xb,Or.inl chainP.1⟩
        exact walk_trans (side_walk ⟨xo,hx⟩ ⟨inb b (by simp),lb⟩ ed)
          (contract_path @no3 (b::t) nt chainP.2 inb rfl tlast lb hy)
termination_by p.length

theorem actual_contracted_robust {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (large : 5 ≤ ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {L : List (Vertex k n)} (ln : L.Nodup) (inA : ∀ q∈L, A q) (size : 5≤L.length) :
    Robust (Contract (Induced G.adj A) (LowAt (Induced G.adj A)))
      (fun x => A x ∧ ¬ LowAt (Induced G.adj A) x) := by
  intro d x y hx hy xd yd
  obtain ⟨p,nd,ch,hs,he,all⟩ := walk_has_simple_path (bm.1 d x y hx.1 hy.1 xd yd)
  have chB := chain_induced p ch (fun v m => (all v m).1)
  have no3 := fun {a b c} ne ab bc la lb lc =>
    actual_block_no_three_lows sat large bm ln inA size (u:=a) (z:=b) (v:=c) ab bc ne la lb lc
  have P := contract_path @no3 p nd chB all hs he hx.2 hy.2
  exact walk_mono P (fun z hz => ⟨⟨hz.1.1,hz.2⟩,hz.1.2⟩)

theorem actual_contracted_min_two {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (large : 5 ≤ ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {L : List (Vertex k n)} (ln : L.Nodup) (inA : ∀ q∈L, A q) (size : 5≤L.length)
    {X : List (Vertex k n)} (xn : X.Nodup)
    (inX : ∀ q∈X, A q ∧ ¬LowAt (Induced G.adj A) q) (xs : 3≤X.length)
    {x : Vertex k n} (hx : A x ∧ ¬LowAt (Induced G.adj A) x) :
    ∃ a b, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x a ∧
      Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x b ∧ a≠b := by
  let R := Contract (Induced G.adj A) (LowAt (Induced G.adj A))
  have irr : ∀ {x y}, R x y → x≠y := fun e => e.2.2.1
  obtain ⟨a,b,ea,eb,ne⟩ := roster_robust_min_two
    (actual_contracted_robust sat large bm ln inA size) irr xn inX xs hx
  exact ⟨a,b,ea.1,eb.1,ne⟩

#print axioms contract_path
#print axioms actual_contracted_robust
#print axioms actual_contracted_min_two
end LowerPath
end LongCyclePartite