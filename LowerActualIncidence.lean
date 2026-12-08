import LowerFrameDegrees

namespace LongCyclePartite
namespace LowerPath

@[simp] theorem key_direct_iff {V : Type} {H D : List (V×V)} {S : List V} {e : V×V} :
    ThreadKey.direct e∈threadKeys H S D ↔ e∈H := by
  simp [threadKeys,List.mem_map]
@[simp] theorem key_single_iff {V : Type} {H D : List (V×V)} {S : List V} {x : V} :
    ThreadKey.singleton x∈threadKeys H S D ↔ x∈S := by
  simp [threadKeys,List.mem_map]
@[simp] theorem key_double_iff {V : Type} {H D : List (V×V)} {S : List V} {e : V×V} :
    ThreadKey.double e∈threadKeys H S D ↔ e∈D := by
  simp [threadKeys,List.mem_map]

theorem localThread_incident_adj {V : Type} {R : V → V → Prop} {j : ThreadKey V} {f : ThreadEnds V}
    (sym : ∀ {a b}, R a b → R b a) (ok : LocalThread R j f)
    {x y : V} (inE : incidentTo x y f) : R x y := by
  have hh := localThread_near @sym ok
  rcases inE with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hh.1
  · exact hh.2

private theorem direct_incides {V : Type} {R : V → V → Prop} {x y : V} {d : ThreadEnds V}
    (ok : LocalThread R (.direct (x,y)) d) : incidentTo x y d ∧ incidentTo y x d := by
  cases ok
  exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩

private theorem single_incides {V : Type} {R : V → V → Prop} {x y : V} {d : ThreadEnds V}
    (ok : LocalThread R (.singleton y) d) (yx : R y x) : incidentTo x y d := by
  cases ok with
  | singleton a b eq l ha hb dp =>
    rcases dp.2 x yx with l|r
    · exact Or.inl ⟨l,rfl⟩
    · exact Or.inr ⟨r,rfl⟩

private theorem double_incides_first {V : Type} {R : V → V → Prop}
    {x y w : V} {d : ThreadEnds V}
    (ok : LocalThread R (.double (y,w)) d) (yx : R y x) (ne : x≠w) : incidentTo x y d := by
  cases ok with
  | double a b c neq l r ha hb deg _ _ =>
    exact Or.inl ⟨(deg.2 x yx).resolve_right ne,rfl⟩

private theorem double_incides_last {V : Type} {R : V → V → Prop}
    {x y w : V} {d : ThreadEnds V}
    (ok : LocalThread R (.double (w,y)) d) (yx : R y x) (ne : x≠w) : incidentTo x y d := by
  cases ok with
  | double a b c neq l r ha hb _ deg _ =>
    exact Or.inr ⟨(deg.2 x yx).resolve_left ne,rfl⟩

theorem actual_thread_incidence {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 5≤ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length)
    {es : List (Vertex k n×Vertex k n)} (exactE : ExactEdges G es)
    (defaultV : Vertex k n) :
    ∃ (S : List (Vertex k n)) (get : ThreadKey (Vertex k n) → ThreadEnds (Vertex k n)),
      let E := edgeInsideList es A
      let F := threadKeys (edgeNeither (blockLowBit G A) E) S (doubleEdges G A es)
      F.Nodup ∧ (∀ t∈F, LocalThread (Induced G.adj A) t (get t)) ∧
        E.length+(highListOf G A vs).length=F.length+(insideList vs A).length ∧
        (∀ x∈highListOf G A vs, degreeAt (F.map (ThreadEnds.pair ∘ get)) x=degreeAt E x) ∧
        (∀ x, ¬ LowAt (Induced G.adj A) x → ∀ y, Induced G.adj A x y → ∃ t∈F, incidentTo x y (get t)) := by
  classical
  let B := Induced G.adj A
  let E := edgeInsideList es A
  let Y := lowList G A vs
  let H := edgeNeither (blockLowBit G A) E
  let D := doubleEdges G A es
  obtain ⟨S,eqS,ndF,chooseF,rank⟩ := actual_local_threads_exist sat el bm vn all size exactE
  let F := threadKeys H S D
  let get : ThreadKey (Vertex k n) → ThreadEnds (Vertex k n) :=
    fun t => if hm : t∈F then Classical.choose (chooseF t hm) else ⟨defaultV,defaultV,defaultV,defaultV⟩
  have sound : ∀ t∈F, LocalThread B t (get t) := by
    intro t tm
    simp [get,tm,Classical.choose_spec (chooseF t tm)]
  have en : E.Nodup := edge_inside_nd exactE.1 _
  have orE : ∀ a b, (a,b)∈E → (b,a)∉E :=
    fun a b ha hb => exactE.2.1 _ _ (edge_inside_mem.mp ha).1 (edge_inside_mem.mp hb).1
  have irE : ∀ e∈E,e.1≠e.2 := by
    intro e em
    obtain ⟨a,b⟩ := e
    intro eq
    have e' := (exactE.2.2 a b).mpr (Or.inl (edge_inside_mem.mp em).1)
    exact G.partite e' (congrArg Prod.fst eq)
  have ex := induced_edges_complete exactE A
  have sym : ∀ {a b}, B a b → B b a := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have orient : ∀ {e f : Vertex k n×Vertex k n}, e∈es → f∈es → (e.1,e.2)≠(f.2,f.1) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ em fm eq
    have eq1 : a=d := congrArg Prod.fst eq
    have eq2 : b=c := congrArg Prod.snd eq
    subst c
    subst d
    exact exactE.2.1 _ _ em fm
  have fH : ∀ {e}, e∈H → e∈es := by
    rintro ⟨a,b⟩ e
    exact (edge_inside_mem.mp (List.mem_filter.mp e).1).1
  have fD : ∀ {e}, e∈D → e∈es := by
    rintro ⟨a,b⟩ e
    exact (double_mem.mp e).1
  have ne : ∀ j∈F, (get j).a≠(get j).b := fun j jm => localThread_distinct (sound j jm)
  have inj : ∀ x i, i∈F → ∀ j, j∈F → ∀ y, incidentTo x y (get i) → incidentTo x y (get j) → i=j := by
    intro x i im j jm y ih jh
    apply origins_unique (incident_origin @sym (sound i im) ih) (incident_origin @sym (sound j jm) jh)
    · intro e f ei jf
      exact orient (fH (key_direct_iff.mp (ei ▸ im))) (fH (key_direct_iff.mp (jf ▸ jm)))
    · intro e f ei jf
      exact orient (fD (key_double_iff.mp (ei ▸ im))) (fD (key_double_iff.mp (jf ▸ jm)))
    · intro z w ly lz lw yz yw
      apply Classical.byContradiction
      intro ez
      exact actual_block_no_three_lows sat el bm (inside_nd vn A)
        (fun _ m => (inside_mem.mp m).2) size (sym yz) yw ez lz ly lw
  have cv : ∀ x, ¬LowAt B x → ∀ y, B x y → ∃ j∈F, incidentTo x y (get j) := by
    intro x hx y xy
    by_cases ly : LowAt B y
    · by_cases has : ∃ w, LowAt B w ∧ B y w
      · obtain ⟨w,lw,yw⟩ := has
        have dd : (y,w)∈D ∨ (w,y)∈D := by
          rcases (exactE.2.2 _ _).mp yw.1 with h|h
          · exact Or.inl (double_mem.mpr ⟨h,yw.2.1,yw.2.2,ly,lw⟩)
          · exact Or.inr (double_mem.mpr ⟨h,yw.2.2,yw.2.1,lw,ly⟩)
        have xw : x≠w := fun e => hx (e.symm ▸ lw)
        rcases dd with dd|dd
        · have km : ThreadKey.double (y,w)∈F := key_double_iff.mpr dd
          refine ⟨_,km,?_⟩
          exact double_incides_first (sound _ km) (sym xy) xw
        · have km : ThreadKey.double (w,y)∈F := key_double_iff.mpr dd
          refine ⟨_,km,?_⟩
          exact double_incides_last (sound _ km) (sym xy) xw
      · have empty : neighborsIn D y=[] := by
          cases h : neighborsIn D y with
          | nil => rfl
          | cons z r =>
            have g : z∈neighborsIn D y := by simp [h]
            rcases mem_neighborsIn.mp g with p|p
            · obtain ⟨e,yy,zz,_,l⟩ := double_mem.mp p
              exact False.elim (has ⟨z,l,⟨(exactE.2.2 _ _).mpr (Or.inl e),yy,zz⟩⟩)
            · obtain ⟨e,zz,yy,l,_⟩ := double_mem.mp p
              exact False.elim (has ⟨z,l,⟨(exactE.2.2 _ _).mpr (Or.inr e),yy,zz⟩⟩)
        have sm : y∈S := by
          rw [eqS]
          exact List.mem_filter.mpr ⟨mem_low_list.mpr ⟨all y,xy.2.2,ly⟩,by simp [empty]⟩
        have km : ThreadKey.singleton y∈F := key_single_iff.mpr sm
        refine ⟨_,km,?_⟩
        exact single_incides (sound _ km) (sym xy)
    · have dd : (x,y)∈H ∨ (y,x)∈H := by
        have f {z : Vertex k n} (h : ¬ LowAt B z) : blockLowBit G A z=false := by
          cases c : blockLowBit G A z with
          | false => rfl
          | true => exact False.elim (h (low_bit_true.mp c))
        rcases (ex x y).mp xy with a|b
        · exact Or.inl (List.mem_filter.mpr ⟨a,by simp [f hx,f ly]⟩)
        · exact Or.inr (List.mem_filter.mpr ⟨b,by simp [f hx,f ly]⟩)
      rcases dd with a|b
      · have km : ThreadKey.direct (x,y)∈F := key_direct_iff.mpr a
        refine ⟨_,km,?_⟩
        exact (direct_incides (sound _ km)).1
      · have km : ThreadKey.direct (y,x)∈F := key_direct_iff.mpr b
        refine ⟨_,km,?_⟩
        exact (direct_incides (sound _ km)).2
  refine ⟨S,get,ndF,sound,rank,?_,cv⟩
  intro x xm
  have hx := (mem_high_list.mp xm).2.2
  exact incidence_accounting ndF x en orE irE ne
    (fun i im j jm y => inj x i im j jm y) (fun y =>
      ⟨fun h => cv x hx y ((ex x y).mpr h),
        fun ⟨j,jm,hi⟩ => (ex x y).mp (localThread_incident_adj @sym (sound j jm) hi)⟩)

#print axioms actual_thread_incidence
end LowerPath
end LongCyclePartite