import LowerRankCharging

namespace LongCyclePartite
namespace LowerPath

private theorem eq_other_from_same_pair {V : Type} {x a b : V} {e : V×V}
    (ir : e.1≠e.2) (ha : EdgeEq x a e) (hb : EdgeEq x b e) : a=b := by
  rcases ha with ⟨x₁,a₁⟩|⟨x₁,a₁⟩ <;> rcases hb with ⟨x₂,b₂⟩|⟨x₂,b₂⟩
  · exact a₁.trans b₂.symm
  · exact False.elim (ir (x₁.symm.trans x₂))
  · exact False.elim (ir (x₂.symm.trans x₁))
  · exact a₁.trans b₂.symm

private theorem degree_three_exhaust {V : Type} [BEq V] [LawfulBEq V]
    {R : V → V → Prop} {E : List (V×V)} (nd : E.Nodup)
    (orient : ∀ a b, (a,b)∈E → (b,a)∉E)
    (noLoop : ∀ e∈E,e.1≠e.2)
    (ex : ∀ a b, R a b ↔ (a,b)∈E ∨ (b,a)∈E)
    {x a b c : V} (deg : degreeAt E x=3)
    (xa : R x a) (xb : R x b) (xc : R x c) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∀ t, R x t → t=a ∨ t=b ∨ t=c := by
  let L := neighborsIn E x
  have ln : L.Nodup := neighborsIn_nodup nd orient x
  have len : L.length=3 := (degree_eq_neighborsIn noLoop x).symm.trans deg
  have mem {y : V} : R x y → y∈L := fun e => mem_neighborsIn.mpr ((ex x y).mp e)
  intro t xt
  by_cases ta : t=a
  · exact Or.inl ta
  by_cases tb : t=b
  · exact Or.inr (Or.inl tb)
  by_cases tc : t=c
  · exact Or.inr (Or.inr tc)
  have f : ([t,a,b,c] : List V).Nodup := by simp [ta,tb,tc,ab,ac,bc]
  have sub : ∀ {y}, y∈([t,a,b,c] : List V) → y∈L := by
    intro y h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · exact mem xt
    · exact mem xa
    · exact mem xb
    · exact mem xc
  have h := sub_length_left_nodup f @sub
  change 4≤L.length at h
  omega

private theorem extra_at_most_one {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (Q : Skeleton G A vs es) {i j : ThreadKey (CoreV k n)}
    (im : i∈Q.extra) (jm : j∈Q.extra) {x : CoreV k n}
    (ia : x=(Q.get i).a ∨ x=(Q.get i).b) (ja : x=(Q.get j).a ∨ x=(Q.get j).b)
    (deg : degreeAt Q.extraEdges x=1) : i=j := by
  classical
  let sig := endsKey ∘ Q.get
  let f := fun t => x==(sig t).1 || x==(sig t).2
  have support : ∀ t∈Q.extra, (sig t).1≠(sig t).2 := by
    intro t tm ne
    have d := localThread_distinct (Q.sound t (Q.extraSub t tm))
    rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
    · exact d (a.trans (ne.trans b.symm))
    · exact d (a.trans (ne.symm.trans b.symm))
  have eq := degreeAt_filter_edges Q.extra sig x support
  change degreeAt Q.extraEdges x=(Q.extra.filter f).length at eq
  have inF : ∀ {t}, t∈Q.extra → (x=(Q.get t).a ∨ x=(Q.get t).b) → t∈Q.extra.filter f := by
    intro t tm occ
    apply List.mem_filter.mpr
    refine ⟨tm,?_⟩
    have h : x=(sig t).1 ∨ x=(sig t).2 := by
      rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
      · exact occ.elim (fun h => Or.inl (h.trans a)) (fun h => Or.inr (h.trans b))
      · exact occ.elim (fun h => Or.inr (h.trans a)) (fun h => Or.inl (h.trans b))
    simpa [f] using h
  apply Classical.byContradiction
  intro ne
  have len := two_members_length (Q.extraNd.filter f) (inF im ia) (inF jm ja) ne
  omega

def Arm {V : Type} (R : V → V → Prop) (u a c : V) : Prop :=
  (c=a ∧ R u a) ∨ (LowAt R c ∧ R u c ∧ R c a ∧ NeighborPair R c u a)

private theorem local_arm_of_not_double {V : Type} {R : V → V → Prop}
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

theorem bad_end_arm {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 5≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (Q : Skeleton G A vs es)
    {u z w v : CoreV k n}
    (uz : Induced G.adj A u z) (zw : Induced G.adj A z w)
    (wv : Induced G.adj A w v) (uv : Induced G.adj A u v)
    (lz : LowAt (Induced G.adj A) z) (lw : LowAt (Induced G.adj A) w)
    (hu : ¬ LowAt (Induced G.adj A) u) (hv : ¬ LowAt (Induced G.adj A) v)
    {j₀ : ThreadKey (CoreV k n)} (j0 : j₀∈Q.extra) (same : EdgeEq u v (Q.get j₀).pair)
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
    exact av (eq_other_from_same_pair dj keya (from_high_neighbor ok ci hv).2)
  have cz : c≠z := by
    intro h
    subst c
    exact av (eq_other_from_same_pair dj keya (from_two_lows @sym ok ci lz lw hv zw wv))
  have jn : j≠j₀ := by
    intro h
    have d0 := localThread_distinct (Q.sound _ (Q.extraSub _ j0))
    exact av (eq_other_from_same_pair d0 (h ▸ keya) same)
  have noD : ∀ p, j≠.double p := by
    rintro ⟨x,y⟩ e
    have dm : (x,y)∈doubleEdges G A es := key_double_iff.mp (e ▸ jm)
    have em : j∈Q.extra := e.symm ▸ Q.doubleIn x y dm
    exact jn (extra_at_most_one Q em j0 (keya.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      (same.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) up)
  have arm := local_arm_of_not_double @sym ok noD keya ci
  have ia : A a := by
    rcases arm with ⟨_,e⟩|⟨_,_,e,_⟩
    · exact e.2.2
    · exact e.2.2
  have ue : u∈X := mem_high_list.mpr ⟨all u,uz.2.1,hu⟩
  have old3 : degreeAt (edgeInsideList es A) u=3 := by
    have dd := Q.degreeAdd u ue
    change degreeAt (edgeInsideList es A) u=degreeAt Q.simpleEdges u+degreeAt Q.extraEdges u at dd
    omega
  have orient : ∀ a b, (a,b)∈edgeInsideList es A → (b,a)∉edgeInsideList es A :=
    fun a b ha hb => exactE.2.1 _ _ (edge_inside_mem.mp ha).1 (edge_inside_mem.mp hb).1
  have noLoop : ∀ e∈edgeInsideList es A,e.1≠e.2 := by
    rintro ⟨a,b⟩ em
    exact ir ((induced_edges_complete exactE A _ _).mpr (Or.inl em))
  have cap := degree_three_exhaust (edge_inside_nd exactE.1 A) orient noLoop
    (induced_edges_complete exactE A) old3 uv uz uc (fun eq => hv (eq.symm ▸ lz)) cv.symm cz.symm
  exact ⟨a,c,au,av,ia,ea.2.1,cv,cz,uc,arm,cap⟩

#print axioms bad_end_arm
end LowerPath
end LongCyclePartite