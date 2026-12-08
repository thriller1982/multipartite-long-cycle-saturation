import LowerEvenCorePath

namespace LongCyclePartite
namespace LowerPath

private theorem fixed_end_unique {V : Type} {x a b : V} {e : V×V}
    (ir : e.1≠e.2) (ha : EdgeEq x a e) (hb : EdgeEq x b e) : a=b := by
  rcases ha with ⟨x₁,a₁⟩|⟨x₁,a₁⟩ <;> rcases hb with ⟨x₂,b₂⟩|⟨x₂,b₂⟩
  · exact a₁.trans b₂.symm
  · exact False.elim (ir (x₁.symm.trans x₂))
  · exact False.elim (ir (x₂.symm.trans x₁))
  · exact a₁.trans b₂.symm

theorem single_mid_same_thread {V : Type} {R : V → V → Prop} {x z y : V}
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

theorem no_double_standard_keys {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (Q : Skeleton G A vs es) (no : doubleEdges G A es=[])
    {j : ThreadKey (CoreV k n)} (jm : j∈standardThreads G A es Q.single) :
    ∀ p,j≠.double p := by
  intro p h
  subst j
  have n := key_double_iff.mp jm
  rw [no] at n
  cases n

theorem arm_if_thread_short {V : Type} {R : V → V → Prop}
    {i : ThreadKey V} {f : ThreadEnds V} (sym : ∀ {x y}, R x y → R y x)
    (ok : LocalThread R i f) (nod : ∀ p, i≠.double p)
    {u a c : V} (e : EdgeEq u a f.pair) (r : incidentTo u c f) : Arm R u a c := by
  cases ok with
  | direct h ne la lb =>
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases r with ⟨x₀,z₀⟩|⟨x₀,z₀⟩
    · exact Or.inl ⟨z₀,h⟩
    · exact False.elim (ne x₀)
    · exact False.elim (ne x₀.symm)
    · exact Or.inl ⟨z₀,sym h⟩
  | singleton a b eq lo la lb d =>
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases r with ⟨x₀,rfl⟩|⟨x₀,rfl⟩
    · exact Or.inr ⟨lo,a,b,d⟩
    · exact False.elim (eq x₀)
    · exact False.elim (eq x₀.symm)
    · exact Or.inr ⟨lo,sym b,sym a,⟨d.1.symm,fun w h => (d.2 w h).symm⟩⟩
  | double => exact False.elim (nod _ rfl)

theorem short_mixed_arm {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 5≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (Q : Skeleton G A vs es) (empty : doubleEdges G A es=[])
    {u z v : CoreV k n}
    (uz : Induced G.adj A u z) (zv : Induced G.adj A z v) (uv : Induced G.adj A u v)
    (lz : LowAt (Induced G.adj A) z)
    (hu : ¬ LowAt (Induced G.adj A) u) (hv : ¬ LowAt (Induced G.adj A) v)
    (ud : degreeAt Q.simpleEdges u=2) (up : degreeAt Q.extraEdges u=1) :
    ∃ a c, a≠u ∧ a≠v ∧ A a ∧ ¬LowAt (Induced G.adj A) a ∧
      c≠v ∧ c≠z ∧ Induced G.adj A u c ∧ Arm (Induced G.adj A) u a c ∧
      ∀ t, Induced G.adj A u t → t=v ∨ t=z ∨ t=c := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  have five' : 5≤X.length := five
  have xnd : X.Nodup := (inside_nd vn _).filter _
  have sym : ∀ {x y}, B x y → B y x := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have ir : ∀ {x y}, B x y → x≠y := fun e h => G.partite e.1 (congrArg Prod.fst h)
  obtain ⟨a,b,ea,eb,ab⟩ := actual_contracted_min_two sat el bm (inside_nd vn A)
    (fun _ q => (inside_mem.mp q).2) size xnd (fun _ q => (mem_high_list.mp q).2)
    (by omega) ⟨uz.2.1,hu⟩
  have outsider : ∃ a, Contract B (LowAt B) u a ∧ a≠v := by
    by_cases h : a=v
    · exact ⟨b,eb,fun e => ab (h.trans e.symm)⟩
    · exact ⟨a,ea,h⟩
  obtain ⟨a,ea,av⟩ := outsider
  have au : a≠u := ea.2.2.1.symm
  obtain ⟨j,jm,keya⟩ := (contract_thread_iff @sym Q.sound Q.rawCover).mp ea
  have ok := Q.sound j jm
  have dj := localThread_distinct ok
  have near : ∃ c, incidentTo u c (Q.get j) := by
    rcases keya with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨_,Or.inl ⟨x,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨x,rfl⟩⟩
  obtain ⟨c,ci⟩ := near
  have uc := localThread_incident_adj @sym ok ci
  have cv : c≠v := by
    intro h
    subst c
    exact av (fixed_end_unique dj keya (from_high_neighbor ok ci hv).2)
  have cz : c≠z := by
    intro h
    subst c
    exact av (fixed_end_unique dj keya (single_mid_same_thread ok ci lz hv zv (ir uv)))
  have nd := no_double_standard_keys Q empty jm
  have arm := arm_if_thread_short @sym ok nd keya ci
  have ia : A a := by
    rcases arm with ⟨_,e⟩|⟨_,_,e,_⟩
    · exact e.2.2
    · exact e.2.2
  have ue : u∈X := mem_high_list.mpr ⟨all u,uz.2.1,hu⟩
  have old3 : degreeAt (edgeInsideList es A) u=3 := by
    rw [Q.degreeAdd u ue]
    change degreeAt Q.simpleEdges u+degreeAt Q.extraEdges u=3
    rw [ud,up]
  have orient : ∀ a b, (a,b)∈edgeInsideList es A → (b,a)∉edgeInsideList es A :=
    fun a b ha hb => exactE.2.1 _ _ (edge_inside_mem.mp ha).1 (edge_inside_mem.mp hb).1
  have noLoop : ∀ e∈edgeInsideList es A,e.1≠e.2 := by
    rintro ⟨a,b⟩ em
    exact ir ((induced_edges_complete exactE A _ _).mpr (Or.inl em))
  have vz : v≠z := fun eq => hv (eq.symm ▸ lz)
  have nod : ([v,z,c] : List (CoreV k n)).Nodup := by simp [vz,cv.symm,cz.symm]
  have all3 : ∀ t∈([v,z,c] : List (CoreV k n)), B u t := by
    intro t tm
    simp at tm
    rcases tm with rfl|rfl|rfl
    · exact uv
    · exact uz
    · exact uc
  have cap := degree_roster_exhaust (edge_inside_nd exactE.1 A) orient noLoop
    (induced_edges_complete exactE A) nod all3 old3
  exact ⟨a,c,au,av,ia,ea.2.1,cv,cz,uc,arm,by simpa using cap⟩

#print axioms short_mixed_arm
end LowerPath
end LongCyclePartite