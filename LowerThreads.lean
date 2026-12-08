import LowerCross

namespace LongCyclePartite
namespace LowerPath

private theorem chain_stays {V : Type} {R : V → V → Prop} {P Q : V → Prop}
    (step : ∀ {x y}, P x → Q x → Q y → R x y → P y)
    {l : List V} (c : chain R l) (all : ∀ z ∈ l, Q z)
    (start : ∀ z, l.head? = some z → P z) : ∀ z ∈ l, P z := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have pa := start a rfl
    intro z zm
    rcases List.mem_cons.mp zm with rfl|zm
    · exact pa
    · cases t with
      | nil => cases zm
      | cons b t =>
        apply ih c.2 (fun w h => all w (List.mem_cons_of_mem _ h)) _ z zm
        intro w h
        have eq : b=w := Option.some.inj h
        subst w
        exact step pa (all a (by simp)) (all b (by simp)) c.1

theorem robust_closed_after_delete {V : Type} {R : V → V → Prop} {A S : V → Prop}
    (rob : Robust R A) {d a b : V} (ha : A a) (hb : A b) (ad : a≠d) (bd : b≠d)
    (inside : S a) (outside : ¬S b)
    (step : ∀ {x y}, S x → Induced R A x y → y≠d → S y) : False := by
  obtain ⟨l,c,f,e,all⟩ := rob d a b ha hb ad bd
  apply outside
  apply chain_stays (P:=S) (Q:=fun y => A y ∧ y≠d) _ c all _ b (getLast_mem e)
  · intro x y sx ax ay h
    exact step sx ⟨h,ax.1,ay.1⟩ ay.2
  · intro x hx
    have eq : a=x := Option.some.inj (f.symm.trans hx)
    exact eq ▸ inside

def LowAt {V : Type} (R : V → V → Prop) (z : V) : Prop :=
  ∃ a b, R z a ∧ R z b ∧ NeighborPair R z a b

theorem low_spec {V : Type} {R : V → V → Prop} {z a : V}
    (l : LowAt R z) (za : R z a) : ∃ b, R z b ∧ NeighborPair R z a b := by
  obtain ⟨u,v,zu,zv,hh⟩ := l
  rcases hh.2 a za with rfl|rfl
  · exact ⟨v,zv,hh⟩
  · exact ⟨u,zu,hh.1.symm,fun w h => (hh.2 w h).symm⟩

theorem actual_block_no_three_lows {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (large : 5 ≤ ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {L : List (Vertex k n)} (ln : L.Nodup) (inA : ∀ q∈L, A q) (size : 5≤L.length)
    {u z v : Vertex k n} (uz : Induced G.adj A u z) (zv : Induced G.adj A z v)
    (uv : u≠v)
    (lu : LowAt (Induced G.adj A) u) (lz : LowAt (Induced G.adj A) z)
    (lv : LowAt (Induced G.adj A) v) : False := by
  let B := Induced G.adj A
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have neq : ∀ {x y}, B x y → x≠y :=
    fun h e => G.partite h.1 (congrArg Prod.fst e)
  have cut : ∀ {x y}, A x → A y → longPath G.adj ell x y → longPath B ell x y :=
    fun x y => maximal_robust_captures G.symmetric bm x y
  obtain ⟨x,ux,du⟩ := low_spec lu uz
  obtain ⟨y,vy,dv⟩ := low_spec lv (sym zv)
  have dz : NeighborPair B z u v := by
    obtain ⟨a,b,za,zb,d⟩ := lz
    refine ⟨uv,?_⟩
    intro w h
    rcases neighbors_exhaust d (sym uz) zv uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d.2 w h
    · exact (d.2 w h).symm
  have zu := (neq uz).symm
  have vz := (neq zv).symm
  have xu := (neq ux).symm
  by_cases e : B u v
  · rcases du.2 v e with f|f
    · exact vz f
    · subst x
      obtain ⟨q,qm,qn⟩ := exists_outside_roster (r:=[u,z,v]) ln (by simp; omega)
      have qu : q≠u := fun h => qn (by simp [h])
      have qzv : ¬(q=z ∨ q=v) := by
        intro h
        rcases h with h|h <;> exact qn (by simp [h])
      apply robust_closed_after_delete (S:=fun w => w=z ∨ w=v) bm.1 uz.2.2 (inA q qm)
        zu qu (Or.inl rfl) qzv
      have d : NeighborPair B v z u := by
        rcases dv.2 u (sym e) with f|f
        · exact False.elim ((neq uz) f)
        · simpa [f] using dv
      intro i j ij e' ju
      rcases ij with rfl|rfl
      · exact Or.inr ((dz.2 j e').resolve_left ju)
      · exact Or.inl ((d.2 j e').resolve_right ju)
  · have xv : x≠v := fun h => e (h ▸ ux)
    have noXZ : ¬G.adj x z := by
      intro h
      have zx : B z x := ⟨G.symmetric h,uz.2.2,ux.2.2⟩
      exact (dz.2 x zx).elim xu xv
    have noUV : ¬G.adj u v := fun h => e ⟨h,uz.2.1,zv.2.2⟩
    have e' := three_edge_has_shortcut sym (fun h => h.1) sat large (sym ux) uz zv noXZ noUV
      (neq ux) uv du.1 (neq zv) ⟨du.1.symm,fun w h => (du.2 w h).symm⟩ dz
      (cut ux.2.2 uz.2.2) (cut uz.2.1 zv.2.2) (cut ux.2.2 zv.2.2)
    have xy : x=y := (dv.2 x ⟨G.symmetric e',zv.2.2,ux.2.2⟩).resolve_left du.1.symm
    subst y
    obtain ⟨q,qm,qn⟩ := exists_outside_roster (r:=[x,u,z,v]) ln (by simp; omega)
    have qx : q≠x := fun h => qn (by simp [h])
    have qout : ¬(q=u ∨ q=z ∨ q=v) := by
      intro h
      rcases h with h|h|h <;> exact qn (by simp [h])
    apply robust_closed_after_delete (S:=fun w => w=u ∨ w=z ∨ w=v)
      bm.1 uz.2.1 (inA q qm) (neq ux) qx (Or.inl rfl) qout
    intro i j ij e'' jx
    rcases ij with rfl|rfl|rfl
    · exact Or.inr (Or.inl ((du.2 j e'').resolve_right jx))
    · exact (dz.2 j e'').elim Or.inl (fun h => Or.inr (Or.inr h))
    · exact Or.inr (Or.inl ((dv.2 j e'').resolve_right jx))

#print axioms robust_closed_after_delete
#print axioms actual_block_no_three_lows

end LowerPath
end LongCyclePartite