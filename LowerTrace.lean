import LowerBundleSplit

namespace LongCyclePartite
namespace LowerPath

theorem from_high_neighbor {V : Type} {R : V → V → Prop} {x y : V}
    {d : ThreadEnds V} {j : ThreadKey V}
    (good : LocalThread R j d) (hit : incidentTo x y d) (hi : ¬ LowAt R y) :
    (j=.direct (x,y) ∨ j=.direct (y,x)) ∧ EdgeEq x y d.pair := by
  cases good with
  | direct e n ha hb =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨Or.inl rfl,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨Or.inr rfl,Or.inr ⟨rfl,rfl⟩⟩
  | singleton e f n l ha hb dp =>
    rcases hit with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact False.elim (hi l)
  | double a b c n l r ha hb da db sh =>
    rcases hit with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact False.elim (hi l)
    · exact False.elim (hi r)

private theorem from_one_low {V : Type} {R : V → V → Prop} {x z y : V}
    {d : ThreadEnds V} {j : ThreadKey V}
    (good : LocalThread R j d) (hit : incidentTo x z d)
    (lo : LowAt R z) (hi : ¬ LowAt R y) (zy : R z y) (xy : x≠y) :
    EdgeEq x y d.pair := by
  cases good with
  | direct e n ha hb =>
    rcases hit with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact False.elim (hb lo)
    · exact False.elim (ha lo)
  | singleton e f n l ha hb dp =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,(dp.2 _ zy).resolve_left xy.symm⟩
    · exact Or.inr ⟨rfl,(dp.2 _ zy).resolve_right xy.symm⟩
  | double a b c n l r ha hb da db sh =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases da.2 _ zy with e|e
      · exact False.elim (xy e.symm)
      · exact False.elim (hi (e.symm ▸ r))
    · rcases db.2 _ zy with e|e
      · exact False.elim (hi (e.symm ▸ l))
      · exact False.elim (xy e.symm)

theorem from_two_lows {V : Type} {R : V → V → Prop} {x z w y : V}
    {d : ThreadEnds V} {j : ThreadKey V}
    (sym : ∀ {i j}, R i j → R j i)
    (good : LocalThread R j d) (hit : incidentTo x z d)
    (lz : LowAt R z) (lw : LowAt R w) (hi : ¬ LowAt R y) (zw : R z w) (wy : R w y) :
    EdgeEq x y d.pair := by
  cases good with
  | direct e n ha hb =>
    rcases hit with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact False.elim (hb lz)
    · exact False.elim (ha lz)
  | singleton e f n l ha hb dp =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases dp.2 _ zw with rfl|rfl <;> contradiction
  | double a b c n l r ha hb da db sh =>
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases da.2 _ zw with e|e
      · exact False.elim (ha (e ▸ lw))
      · subst w
        rcases db.2 _ wy with f|f
        · exact False.elim (hi (f.symm ▸ l))
        · exact Or.inl ⟨rfl,f⟩
    · rcases db.2 _ zw with e|e
      · subst w
        rcases da.2 _ wy with f|f
        · exact Or.inr ⟨rfl,f⟩
        · exact False.elim (hi (f.symm ▸ r))
      · exact False.elim (hb (e ▸ lw))

theorem contract_thread_iff {V : Type} {R : V → V → Prop}
    {F : List (ThreadKey V)} {get : ThreadKey V → ThreadEnds V}
    (sym : ∀ {x y}, R x y → R y x)
    (sound : ∀ t∈F, LocalThread R t (get t))
    (cover : ∀ x, ¬ LowAt R x → ∀ y, R x y → ∃ t∈F, incidentTo x y (get t))
    {x y : V} :
    Contract R (LowAt R) x y ↔ ∃ j∈F, EdgeEq x y (get j).pair := by
  constructor
  · intro l
    obtain ⟨hx,hy,ne,l⟩ := l
    rcases l with e|⟨z,lz,xz,zy⟩|⟨z,w,lz,lw,xz,zw,wy⟩
    · obtain ⟨j,jm,hit⟩ := cover x hx y e
      exact ⟨j,jm,(from_high_neighbor (sound j jm) hit hy).2⟩
    · obtain ⟨j,jm,hit⟩ := cover x hx z xz
      exact ⟨j,jm,from_one_low (sound j jm) hit lz hy zy ne⟩
    · obtain ⟨j,jm,hit⟩ := cover x hx z xz
      exact ⟨j,jm,from_two_lows @sym (sound j jm) hit lz lw hy zw wy⟩
  · rintro ⟨j,jm,h⟩
    have e := localThread_contract (sound j jm)
    rcases h with ⟨x₀,y₀⟩|⟨x₀,y₀⟩
    · exact x₀.symm ▸ y₀.symm ▸ e
    · exact x₀.symm ▸ y₀.symm ▸ contract_symm @sym e

theorem direct_visible_for_double {V : Type} {R : V → V → Prop}
    {F : List (ThreadKey V)} {get : ThreadKey V → ThreadEnds V}
    (sound : ∀ t∈F, LocalThread R t (get t))
    (cover : ∀ x, ¬ LowAt R x → ∀ y, R x y → ∃ t∈F, incidentTo x y (get t))
    {z w : V} (dm : ThreadKey.double (z,w)∈F) :
    ∃ t∈F, (t=.direct ((get (.double (z,w))).a,(get (.double (z,w))).b) ∨
      t=.direct ((get (.double (z,w))).b,(get (.double (z,w))).a)) ∧
      EdgeEq (get (.double (z,w))).a (get (.double (z,w))).b (get t).pair := by
  let d := get (.double (z,w))
  have ok : LocalThread R (.double (z,w)) d := sound _ dm
  have ra {d : ThreadEnds V} (q : LocalThread R (.double (z,w)) d) : R d.a d.b := by
    cases q with
    | double a b c ne l r ha hb da db sh => exact sh
  have hi := localThread_high ok
  obtain ⟨t,tm,h⟩ := cover d.a hi.1 d.b (ra ok)
  exact ⟨t,tm,from_high_neighbor (sound t tm) h hi.2⟩

#print axioms contract_thread_iff
#print axioms direct_visible_for_double
end LowerPath
end LongCyclePartite