import LowerEvenOpen

namespace LongCyclePartite
namespace LowerPath

noncomputable def coreHigh {k n : Nat} (G : HostSubgraph k n)
    (A : CoreV k n → Prop) (x : CoreV k n) : Bool := by
  classical
  exact decide (A x ∧ ¬LowAt (Induced G.adj A) x)

theorem coreHigh_iff {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop} {x : CoreV k n} :
    coreHigh G A x=true ↔ A x ∧ ¬LowAt (Induced G.adj A) x := by
  classical
  simp [coreHigh]

theorem coreLow_iff {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop} {x : CoreV k n}
    (xm : A x) : coreHigh G A x=false ↔ LowAt (Induced G.adj A) x := by
  classical
  cases h : coreHigh G A x with
  | false =>
    constructor
    · intro _
      apply Classical.byContradiction
      intro q
      exact Bool.noConfusion (h.symm.trans (coreHigh_iff.mpr ⟨xm,q⟩))
    · intro _
      rfl
  | true =>
    have q := (coreHigh_iff.mp h).2
    exact ⟨fun f => False.elim (Bool.noConfusion f),fun g => False.elim (q g)⟩

theorem no_double_core_cover {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {es : List (CoreV k n×CoreV k n)} (e : ExactEdges G es) (no : doubleEdges G A es=[]) :
    ∀ {a b}, Induced G.adj A a b → coreHigh G A a || coreHigh G A b := by
  intro a b ab
  cases ha : coreHigh G A a <;> cases hb : coreHigh G A b
  · have l := (coreLow_iff ab.2.1).mp ha
    have r := (coreLow_iff ab.2.2).mp hb
    rcases (e.2.2 _ _).mp ab.1 with h|h
    · have m := double_mem.mpr ⟨h,ab.2.1,ab.2.2,l,r⟩
      rw [no] at m
      cases m
    · have m := double_mem.mpr ⟨h,ab.2.2,ab.2.1,r,l⟩
      rw [no] at m
      cases m
  · rfl
  · rfl
  · rfl

theorem chain_strengthen_distinct {V : Type} {R : V → V → Prop}
    {p : List V} (nd : p.Nodup) (c : chain R p) :
    chain (fun x y => R x y ∧ x≠y) p := by
  induction p with
  | nil => trivial
  | cons x q ih =>
    cases q with
    | nil => trivial
    | cons y q =>
      obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
      exact ⟨⟨c.1,fun e => nm (by simp [e])⟩,ih nn c.2⟩

def ProperVia {V : Type} (R : V → V → Prop) (f : V → Bool) (avoid : V) (x y : V) : Prop :=
  ViaLow R f avoid x y ∧ x≠y

theorem proper_via_symm {V : Type} {R : V → V → Prop} {f : V → Bool} {a x y : V}
    (sym : ∀ {i j}, R i j → R j i) (h : ProperVia R f a x y) : ProperVia R f a y x := by
  obtain ⟨⟨z,l,m,xz,zy⟩,ne⟩ := h
  exact ⟨⟨z,l,m,sym zy,sym xz⟩,ne.symm⟩

theorem core_high_low_missing_exists {k n : Nat}
    {G : HostSubgraph k n} {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length)
    (five : 5≤(highListOf G A vs).length) (low : ∃ t, t∈lowList G A vs) :
    ∃ x∈highListOf G A vs, ∃ y∈lowList G A vs, x.1≠y.1 ∧ ¬G.adj x y := by
  classical
  let B := Induced G.adj A
  let X := highListOf G A vs
  let Y := lowList G A vs
  have xn : X.Nodup := (inside_nd vn _).filter _
  have ofA : ∀ x, A x → x∈X ∨ x∈Y := by
    intro x h
    by_cases q : LowAt B x
    · exact Or.inr (mem_low_list.mpr ⟨all x,h,q⟩)
    · exact Or.inl (mem_high_list.mpr ⟨all x,h,q⟩)
  have ir : ∀ {x y}, G.adj x y → x≠y := fun e h => G.partite e (congrArg Prod.fst h)
  have hi : ∀ x∈X, ∃ a b c, B x a ∧ B x b ∧ B x c ∧
      a≠b ∧ a≠c ∧ b≠c ∧ (a∈X∨a∈Y) ∧ (b∈X∨b∈Y) ∧ (c∈X∨c∈Y) := by
    intro x xm
    have m := (mem_high_list.mp xm).2
    rcases actual_block_degree_split bm.1 ir (inside_nd vn A)
      (fun _ z => (inside_mem.mp z).2) (by omega) m.1 with h|h
    · exact False.elim (m.2 h)
    obtain ⟨a,b,c,xa,xb,xc,ab,ac,bc⟩ := h
    exact ⟨a,b,c,xa,xb,xc,ab,ac,bc,ofA a xa.2.2,ofA b xb.2.2,ofA c xc.2.2⟩
  have ld : ∀ y∈Y, ∃ a b, NeighborPair B y a b := by
    intro y ym
    obtain ⟨a,b,ea,eb,h⟩ := (mem_low_list.mp ym).2.2
    exact ⟨a,b,h⟩
  exact high_low_allowed_in_block
    (fun _ h => (mem_high_list.mp h).2.1) (fun _ h => (mem_low_list.mp h).2.1)
    xn five low ld hi

theorem tight_missing_projects_hamilton {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (tight : ell=2*(highListOf G A vs).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (no : doubleEdges G A es=[])
    {x y : CoreV k n} (xh : coreHigh G A x=true) (ya : A y)
    (yl : LowAt (Induced G.adj A) y) (diff : x.1≠y.1) (miss : ¬G.adj x y) :
    ∃ q b, q.Nodup ∧ q.head?=some x ∧ q.getLast?=some b ∧
      chain (ProperVia (Induced G.adj A) (coreHigh G A) y) q ∧
      Induced G.adj A b y ∧ (∀ t, t∈q ↔ t∈highListOf G A vs) := by
  let X := highListOf G A vs
  let B := Induced G.adj A
  let flag := coreHigh G A
  have xa := (coreHigh_iff.mp xh).1
  have p := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff miss)
  obtain ⟨p,nd,ch,h,t,lo⟩ := maximal_robust_captures G.symmetric bm xa ya p
  have cov : ∀ x, flag x → x∈X := fun x f =>
    mem_high_list.mpr ⟨all x,(coreHigh_iff.mp f).1,(coreHigh_iff.mp f).2⟩
  have yn : flag y=false := (coreLow_iff ya).mpr yl
  have xn : X.Nodup := (inside_nd vn A).filter _
  have adjCover : ∀ {a b}, B a b → flag a || flag b := fun e => no_double_core_cover exactE no e
  obtain ⟨_,full,cp⟩ := tight_high_low_path @adjCover xn cov xh yn nd ch h t (by rwa [tight] at lo)
  obtain ⟨b,hb,tl,pr,ec,_⟩ := alternating_open_projection flag p nd cp h t xh yn
  exact ⟨p.filter flag,b,nd.filter flag,hb,tl,chain_strengthen_distinct (nd.filter flag) pr,ec,
    fun x => ⟨fun m => cov x (List.mem_filter.mp m).2,fun m => full x m⟩⟩

#print axioms core_high_low_missing_exists
#print axioms tight_missing_projects_hamilton
end LowerPath
end LongCyclePartite