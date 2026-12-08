import LowerResidueTwoSingleLongPort

namespace LongCyclePartite
namespace LowerPath

theorem unique_low_low_pair {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) {q r u v : CoreV k n}
    (one : doubleEdges G A es=[(q,r)] ∨ doubleEdges G A es=[(r,q)])
    (uv : Induced G.adj A u v) (ul : LowAt (Induced G.adj A) u) (vl : LowAt (Induced G.adj A) v) :
    (u=q ∧ v=r) ∨ (u=r ∧ v=q) := by
  have a : (u,v)∈doubleEdges G A es ∨ (v,u)∈doubleEdges G A es := by
    rcases (ex.2.2 u v).mp uv.1 with h|h
    · exact Or.inl (double_mem.mpr ⟨h,uv.2.1,uv.2.2,ul,vl⟩)
    · exact Or.inr (double_mem.mpr ⟨h,uv.2.2,uv.2.1,vl,ul⟩)
  rcases a with m|m <;> rcases one with h|h <;> simp [h] at m
  · exact Or.inl m
  · exact Or.inr m
  · exact Or.inr m.symm
  · exact Or.inl m.symm

theorem single_long_interior_opposite_colors {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 4≤ell) {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {z q r a : CoreV k n} (zq : Induced G.adj A z q) (qr : Induced G.adj A q r)
    (ra : Induced G.adj A r a) (za : Induced G.adj A z a)
    (qh : LowAt (Induced G.adj A) q) (rh : LowAt (Induced G.adj A) r)
    (zh : ¬LowAt (Induced G.adj A) z) (ah : ¬LowAt (Induced G.adj A) a)
    (qpair : NeighborPair (Induced G.adj A) q z r) (rpair : NeighborPair (Induced G.adj A) r q a) :
    q.1=a.1 ∧ r.1=z.1 := by
  let B := Induced G.adj A
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have ne : z≠a := fun e => G.partite za.1 (congrArg Prod.fst e)
  have zr : ¬G.adj z r := by
    intro m
    exact (rpair.2 z ⟨G.symmetric m,ra.2.1,za.2.1⟩).elim (fun e => zh (e.symm ▸ qh)) ne
  have qa : ¬G.adj q a := by
    intro m
    exact (qpair.2 a ⟨m,qr.2.1,za.2.2⟩).elim ne.symm (fun e => ah (e.symm ▸ rh))
  exact ⟨degree_two_pair_same_part_in @sym (fun e => e.1) sat el qr ra qa rpair
    (maximal_robust_captures G.symmetric bm qr.2.1 ra.2.2),
    (degree_two_pair_same_part_in @sym (fun e => e.1) sat el zq qr zr qpair
    (maximal_robust_captures G.symmetric bm zq.2.1 qr.2.2)).symm⟩

theorem residue_singleton_old_finishes {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 18≤ell) (even : ∃ s,ell=2*s) (hk : 3≤k) (hn : 0<n)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (has : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    (rank : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length)
    {d : CoreV k n} (dh : coreHigh G A d=true)
    (cubic : ∀ v,coreHigh G A v=true → v≠d → degreeAt (edgeInsideList es A) v=3)
    {z q r a : CoreV k n} (zq : Induced G.adj A z q) (qr : Induced G.adj A q r)
    (ra : Induced G.adj A r a) (za : Induced G.adj A z a)
    (ql : LowAt (Induced G.adj A) q) (rl : LowAt (Induced G.adj A) r)
    (zh : coreHigh G A z=true) (ah : coreHigh G A a=true)
    (qpair : NeighborPair (Induced G.adj A) q z r) (rpair : NeighborPair (Induced G.adj A) r q a)
    (one : doubleEdges G A es=[(q,r)] ∨ doubleEdges G A es=[(r,q)])
    (rest : ∀ w,coreHigh G A w=true → w≠z → w.1=a.1)
    (only : ∀ t,Induced G.adj A z t → LowAt (Induced G.adj A) t → t=q) : False := by
  classical
  let B := Induced G.adj A
  let old := coreHigh G A
  let f := fun t : CoreV k n => decide ((old t=true ∧ t≠z) ∨ t=q)
  have sh : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have qf : old q=false := (coreLow_iff qr.2.1).mpr ql
  have rf : old r=false := (coreLow_iff qr.2.2).mpr rl
  have qrne : q≠r := fun e => G.partite qr.1 (congrArg Prod.fst e)
  have parQ : f q=true := by simp [f]
  have parR : f r=false := by simp [f,rf,qrne.symm]
  have high_not_q {t} (th : old t=true) : t≠q :=
    fun h => Bool.noConfusion (th.symm.trans (h.symm ▸ qf))
  have parOld {t} (th : old t=true) : f t=true ↔ t≠z := by
    simp [f,th,high_not_q th]
  have high_low_alt {u v} (uv : B u v) (uh : old u=true) (vl : LowAt B v) : f u≠f v := by
    have vf : old v=false := (coreLow_iff uv.2.2).mpr vl
    have qeq : v=q ↔ u=z := by
      constructor
      · intro h
        subst v
        exact (qpair.2 u (sh uv)).resolve_right
          (fun e => Bool.noConfusion (uh.symm.trans (e.symm ▸ rf)))
      · intro h
        subst u
        exact only v uv vl
    intro h
    by_cases e : u=z
    · have q := qeq.mpr e
      have a : f u=false := by
        cases t : f u
        · rfl
        · exact False.elim ((parOld uh).mp t e)
      subst v
      exact Bool.noConfusion (a.symm.trans (h.trans parQ))
    · have nq : v≠q := fun t => e (qeq.mp t)
      have fv : f v=false := by simp [f,vf,nq]
      exact Bool.noConfusion (((parOld uh).mpr e).symm.trans (h.trans fv))
  have alt {u v} (uv : B u v) : Alternates B f u v := by
    refine ⟨uv,?_⟩
    cases uh : old u <;> cases vh : old v
    · rcases unique_low_low_pair ex one uv ((coreLow_iff uv.2.1).mp uh)
          ((coreLow_iff uv.2.2).mp vh) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [parQ,parR]
      · simp [parQ,parR]
    · exact fun e => high_low_alt (sh uv) vh ((coreLow_iff uv.2.1).mp uh) e.symm
    · exact high_low_alt uv uh ((coreLow_iff uv.2.2).mp vh)
    · intro eq
      by_cases uz : u=z
      · have vz : v≠z := fun e => G.partite uv.1 (congrArg Prod.fst (uz.trans e.symm))
        exact (parOld uh).mp (eq.trans ((parOld vh).mpr vz)) uz
      · have vz : v≠z := (parOld vh).mp (eq.symm.trans ((parOld uh).mpr uz))
        exact G.partite uv.1 ((rest u uh uz).trans (rest v vh vz).symm)
  have known := single_long_interior_opposite_colors sat (by omega) bm zq qr ra za ql rl
    (coreHigh_iff.mp zh).2 (coreHigh_iff.mp ah).2 qpair rpair
  have oldColors (v) (vh : old v=true) : v.1=a.1 ∨ v.1=z.1 := by
    by_cases e : v=z
    · exact Or.inr (congrArg Prod.fst e)
    · exact Or.inl (rest v vh e)
  have lowColors {u v} (uv : B u v) (ul : LowAt B u) (vl : LowAt B v) : u.1=a.1 ∨ u.1=z.1 := by
    rcases unique_low_low_pair ex one uv ul vl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl known.1
    · exact Or.inr known.2
  have colors := residue_bipartite_no_third sat el even bm ex f @alt dh cubic oldColors @lowColors
    qr.2.1 ql (Or.inl known.1)
  exact two_color_exact_rank_impossible sat el hk hn bm has vn all ex rank colors even

#print axioms unique_low_low_pair
#print axioms single_long_interior_opposite_colors
#print axioms residue_singleton_old_finishes
end LowerPath
end LongCyclePartite


