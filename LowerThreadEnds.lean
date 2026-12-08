import LowerThreads

namespace LongCyclePartite
namespace LowerPath

private theorem walk_first_neighbor {V : Type} {R : V → V → Prop} {S : V → Prop}
    {x y : V} (h : WalkOn R S x y) (xy : x≠y) : ∃ t, R x t ∧ S x ∧ S t := by
  obtain ⟨l,c,f,e,all⟩ := h
  cases l with
  | nil => cases f
  | cons a t =>
    have ae : a=x := Option.some.inj f
    subst a
    cases t with
    | nil => exact False.elim (xy (Option.some.inj e))
    | cons b r => exact ⟨b,c.1,all x (by simp),all b (by simp)⟩

theorem robust_min_two {V : Type} {R : V → V → Prop} {A : V → Prop}
    (rob : Robust R A) (irr : ∀ {x y}, R x y → x≠y)
    (out : ∀ x y, ∃ t, A t ∧ t≠x ∧ t≠y)
    {z : V} (za : A z) : ∃ a b, Induced R A z a ∧ Induced R A z b ∧ a≠b := by
  obtain ⟨t,ta,tz,_⟩ := out z z
  obtain ⟨w,_,wz,wt⟩ := out z t
  obtain ⟨a,za',_,aa,_⟩ := walk_first_neighbor (rob w z t za ta wz.symm wt.symm) tz.symm
  obtain ⟨b,ba,bz,bn⟩ := out z a
  obtain ⟨c,zc',_,ca,cn⟩ := walk_first_neighbor (rob a z b za ba (irr za') bn) bz.symm
  exact ⟨a,c,⟨za',za,aa⟩,⟨zc',za,ca⟩,cn.symm⟩

theorem roster_robust_min_two {V : Type} [BEq V] [LawfulBEq V]
    {R : V → V → Prop} {A : V → Prop} (rob : Robust R A) (irr : ∀ {x y}, R x y → x≠y)
    {L : List V} (nd : L.Nodup) (inA : ∀ q∈L, A q) (size : 3≤L.length)
    {z : V} (za : A z) : ∃ a b, Induced R A z a ∧ Induced R A z b ∧ a≠b := by
  apply robust_min_two rob irr _ za
  intro x y
  obtain ⟨q,qm,qn⟩ := exists_outside_roster (r:=[x,y]) nd (by simp; omega)
  exact ⟨q,inA q qm,(fun h => qn (by simp [h])),(fun h => qn (by simp [h]))⟩

theorem actual_block_degree_split {V : Type} [BEq V] [LawfulBEq V]
    {R : V → V → Prop} {A : V → Prop} (rob : Robust R A) (irr : ∀ {x y}, R x y → x≠y)
    {L : List V} (nd : L.Nodup) (inA : ∀ q∈L, A q) (size : 3≤L.length)
    {z : V} (za : A z) : LowAt (Induced R A) z ∨
      ∃ a b c, Induced R A z a ∧ Induced R A z b ∧ Induced R A z c ∧
        a≠b ∧ a≠c ∧ b≠c := by
  classical
  obtain ⟨a,b,ea,eb,ab⟩ := roster_robust_min_two rob irr nd inA size za
  by_cases c : ∃ w, Induced R A z w ∧ w≠a ∧ w≠b
  · obtain ⟨w,ew,wa,wb⟩ := c
    exact Or.inr ⟨a,b,w,ea,eb,ew,ab,wa.symm,wb.symm⟩
  · apply Or.inl
    refine ⟨a,b,ea,eb,ab,?_⟩
    intro w ew
    by_cases h : w=a
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction (fun g => c ⟨w,ew,h,g⟩))

theorem actual_low_pair_ends {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (large : 5 ≤ ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {L : List (Vertex k n)} (ln : L.Nodup) (inA : ∀ q∈L, A q) (size : 5≤L.length)
    {z w : Vertex k n} (zw : Induced G.adj A z w)
    (lz : LowAt (Induced G.adj A) z) (lw : LowAt (Induced G.adj A) w) :
    ∃ a b, Induced G.adj A z a ∧ Induced G.adj A w b ∧ a≠b ∧
      ¬LowAt (Induced G.adj A) a ∧ ¬LowAt (Induced G.adj A) b ∧
      NeighborPair (Induced G.adj A) z a w ∧ NeighborPair (Induced G.adj A) w z b ∧
      Induced G.adj A a b := by
  let B := Induced G.adj A
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have neq : ∀ {x y}, B x y → x≠y :=
    fun h e => G.partite h.1 (congrArg Prod.fst e)
  have cut : ∀ {x y}, A x → A y → longPath G.adj ell x y → longPath B ell x y :=
    fun x y => maximal_robust_captures G.symmetric bm x y
  obtain ⟨a,za,da⟩ := low_spec lz zw
  obtain ⟨b,wb,db⟩ := low_spec lw (sym zw)
  have La : ¬ LowAt B a := fun h =>
    actual_block_no_three_lows sat large bm ln inA size (sym za) zw da.1.symm h lz lw
  have Lb : ¬ LowAt B b := fun h =>
    actual_block_no_three_lows sat large bm ln inA size zw wb db.1 lz lw h
  have noAW : ¬G.adj a w := by
    intro e
    have e' : B w a := ⟨G.symmetric e,zw.2.2,za.2.2⟩
    rcases db.2 a e' with h|h
    · exact (neq za).symm h
    · have na : LowAt B a := by
        obtain ⟨i,im,hi⟩ := exists_outside_roster (r:=[z,w,a]) ln (by simp; omega)
        -- Delete a. The low pair cannot reach the rest of the block.
        have iA : i≠a := fun f => hi (by simp [f])
        exact False.elim (robust_closed_after_delete (S:=fun t => t=z ∨ t=w)
          bm.1 zw.2.1 (inA i im) (neq za) iA (Or.inl rfl)
          (by intro o; rcases o with o|o <;> exact hi (by simp [o]))
          (by
            intro p t hp et ta
            rcases hp with rfl|rfl
            · exact Or.inr ((da.2 t et).resolve_right ta)
            · have tb : t≠b := by simpa [←h] using ta
              exact Or.inl ((db.2 t et).resolve_right tb)))
      exact La na
  have noZB : ¬G.adj z b := by
    intro e
    rcases da.2 b ⟨e,zw.2.1,wb.2.2⟩ with h|h
    · exact (neq wb).symm h
    · exact noAW (by simpa [←h] using G.symmetric wb.1)
  have ab := three_edge_has_shortcut sym (fun h => h.1) sat large (sym za) zw wb noAW noZB
    (neq za) db.1 da.1 (neq wb)
    ⟨da.1.symm,fun t er => (da.2 t er).symm⟩ db
    (cut za.2.2 zw.2.2) (cut zw.2.1 wb.2.2) (cut za.2.2 wb.2.2)
  exact ⟨a,b,za,wb,(fun h => G.partite ab (congrArg Prod.fst h)),La,Lb,
    ⟨da.1.symm,fun t er => (da.2 t er).symm⟩,db,⟨ab,za.2.2,wb.2.2⟩⟩

#print axioms actual_block_degree_split
#print axioms actual_low_pair_ends
end LowerPath
end LongCyclePartite