import LowerResidueTwoSingleLong

namespace LongCyclePartite
namespace LowerPath

theorem residue_bipartite_no_third {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 18≤ell) (even : ∃ q,ell=2*q)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    (f : CoreV k n→Bool) (alt : ∀ {i j}, Induced G.adj A i j → Alternates (Induced G.adj A) f i j)
    {d : CoreV k n} (dh : coreHigh G A d=true)
    (cubic : ∀ v, coreHigh G A v=true → v≠d → degreeAt (edgeInsideList es A) v=3)
    {c₁ c₂ : Fin k}
    (old : ∀ v,coreHigh G A v=true → v.1=c₁ ∨ v.1=c₂)
    (low_low : ∀ {u v}, Induced G.adj A u v →
      LowAt (Induced G.adj A) u → LowAt (Induced G.adj A) v → u.1=c₁ ∨ u.1=c₂)
    {t : CoreV k n} (ta : A t) (tl : LowAt (Induced G.adj A) t)
    (known : t.1=c₁ ∨ t.1=c₂) :
    ∀ z,A z → z.1=c₁ ∨ z.1=c₂ := by
  let B := Induced G.adj A
  intro z za
  apply Classical.byContradiction
  intro wrong
  let Bad := fun w : CoreV k n => ¬(w.1=c₁ ∨ w.1=c₂)
  let S := fun w : CoreV k n => w≠d ∧ (Bad w ∨ ∃ a, B w a ∧ Bad a)
  have badLow {a} (aa : A a) (bad : Bad a) : LowAt B a := by
    apply Classical.byContradiction
    intro no
    exact bad (old a (coreHigh_iff.mpr ⟨aa,no⟩))
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have zd : z≠d := fun e => wrong (old z (e.symm ▸ dh))
  have td : t≠d := by
    intro e
    have ff := (coreLow_iff ta).mpr tl
    exact Bool.noConfusion (dh.symm.trans (e ▸ ff))
  have out : ¬S t := by
    intro inside
    rcases inside.2 with bad|⟨v,tv,bad⟩
    · exact bad known
    · exact bad (low_low (sym tv) (badLow tv.2.2 bad) tl)
  apply robust_closed_after_delete (S:=S) bm.1 za ta zd td ⟨zd,Or.inl wrong⟩ out
  intro a b ai ab bd
  refine ⟨bd,?_⟩
  rcases ai.2 with bad|⟨v,av,bad⟩
  · exact Or.inr ⟨a,sym ab,bad⟩
  · have ah : coreHigh G A a=true := by
      cases af : coreHigh G A a
      · exact False.elim (bad (low_low (sym av) (badLow av.2.2 bad) ((coreLow_iff av.2.1).mp af)))
      · rfl
    have eq : f b=f v := by
      have h₁ := (alt ab).2
      have h₂ := (alt av).2
      cases ha : f a <;> cases hb : f b <;> cases hv : f v <;> simp_all
    have same := residue_cubic_same_parity_neighbors sat (by omega) bm even ex f @alt av ab eq.symm
      (cubic a ah ai.1)
    exact Or.inl (fun e => bad (e.imp (fun g => same.trans g) (fun g => same.trans g)))

#print axioms residue_bipartite_no_third
end LowerPath
end LongCyclePartite

