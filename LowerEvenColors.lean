import LowerEvenMonoLow

namespace LongCyclePartite
namespace LowerPath

private theorem color_of_alternating_low_walk {V W : Type} {R : V → V → Prop}
    (flag : V → Bool) (color : V → W)
    (pair : ∀ {a b c}, R a b → R b c → flag a=false → flag c=false → color a=color c)
    (p : List V) {a b : V} (c : chain (Alternates R flag) p)
    (f : p.head?=some a) (l : p.getLast?=some b) (la : flag a=false) (lb : flag b=false) :
    color a=color b := by
  cases p with
  | nil => cases f
  | cons a₀ t =>
    have ae : a₀=a := Option.some.inj f
    subst a₀
    cases t with
    | nil => exact congrArg color (Option.some.inj l)
    | cons x q =>
      have xh : flag x=true := by
        cases e : flag x
        · exact False.elim (c.1.2 (la.trans e.symm))
        · rfl
      cases q with
      | nil =>
        have e : x=b := Option.some.inj l
        exact False.elim (Bool.noConfusion (xh.symm.trans (e.symm ▸ lb)))
      | cons y q =>
        have yl : flag y=false := by
          cases e : flag y
          · rfl
          · exact False.elim (c.2.1.2 (xh.trans e.symm))
        have last : (y::q).getLast?=some b := by simpa using l
        exact (pair c.1.1 c.2.1.1 la yl).trans
          (color_of_alternating_low_walk flag color @pair (y::q) c.2.2 rfl last yl lb)
termination_by p.length

theorem tight_all_low_same_part {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 16≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (has : HasThree A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (tight : ell=2*(highListOf G A vs).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (empty : doubleEdges G A es=[])
    (alt : ∀ {a b}, Induced G.adj A a b → Alternates (Induced G.adj A) (coreHigh G A) a b)
    (cube : ∀ x∈highListOf G A vs, degreeAt (edgeInsideList es A) x=3) :
    ∀ x∈lowList G A vs, ∀ y∈lowList G A vs, x.1=y.1 := by
  let B := Induced G.adj A
  let h := coreHigh G A
  have pair : ∀ {a b c}, B a b → B b c → h a=false → h c=false → a.1=c.1 := by
    intro a b c ab bc al cl
    exact tight_low_neighbors_same_host sat el bm vn all tight exactE empty @alt cube
      ⟨G.symmetric ab.1,ab.2.2,ab.2.1⟩ bc ((coreLow_iff ab.2.1).mp al) ((coreLow_iff bc.2.2).mp cl)
  intro x xm y ym
  have xa := (mem_low_list.mp xm).2
  have ya := (mem_low_list.mp ym).2
  obtain ⟨u,v,w,au,av,aw,uv,uw,vw⟩ := has
  have del : ∃ t, A t ∧ t≠x ∧ t≠y := by
    by_cases ux : u=x <;> by_cases uy : u=y
    · exact ⟨v,av,fun h => uv (ux.trans h.symm),fun h => uv (uy.trans h.symm)⟩
    · by_cases vy : v=y
      · exact ⟨w,aw,fun h => uw (ux.trans h.symm),fun h => vw (vy.trans h.symm)⟩
      · exact ⟨v,av,fun h => uv (ux.trans h.symm),vy⟩
    · by_cases vx : v=x
      · exact ⟨w,aw,fun h => vw (vx.trans h.symm),fun h => uw (uy.trans h.symm)⟩
      · exact ⟨v,av,vx,fun h => uv (uy.trans h.symm)⟩
    · exact ⟨u,au,ux,uy⟩
  obtain ⟨d,_,dx,dy⟩ := del
  obtain ⟨l,c,f,t,maybe⟩ := bm.1 d x y xa.1 ya.1 dx.symm dy.symm
  have cc := chain_induced l c (fun v m => (maybe v m).1)
  exact color_of_alternating_low_walk h Prod.fst @pair l (chain_mono @alt l cc) f t
    ((coreLow_iff xa.1).mpr xa.2) ((coreLow_iff ya.1).mpr ya.2)

#print axioms tight_all_low_same_part
end LowerPath
end LongCyclePartite