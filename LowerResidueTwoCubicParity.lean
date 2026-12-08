import LowerResidueTwoCubicSplit

namespace LongCyclePartite
namespace LowerPath

noncomputable def residueOwnerSide {k n : Nat} (G : HostSubgraph k n) (A : CoreV k n → Prop)
    (c : Fin k) (z : CoreV k n) : Bool := by
  classical
  exact if LowAt (Induced G.adj A) z then
    decide (∃ a, Induced G.adj A z a ∧ a.1=c)
  else z.1==c

theorem residue_owner_high {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n → Prop}
    {c : Fin k} {z : CoreV k n} (zh : coreHigh G A z=true) :
    residueOwnerSide G A c z=(z.1==c) := by
  classical
  simp [residueOwnerSide,(coreHigh_iff.mp zh).2]

theorem residue_owner_low {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 4≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    (nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v →
      Induced G.adj A u v → LowAt (Induced G.adj A) z →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False)
    {c : Fin k} {w z : CoreV k n} (wz : Induced G.adj A w z) (zl : LowAt (Induced G.adj A) z) :
    residueOwnerSide G A c z=(w.1==c) := by
  classical
  let B := Induced G.adj A
  let f := coreHigh G A
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have mate {u} (zu : B z u) : f u=true := by
    cases hu : f u
    · exact False.elim (no_edge_between_lows ex empty zu zl ((coreLow_iff zu.2.2).mp hu))
    · rfl
  have paint : (∃ a,B z a ∧ a.1=c) ↔ w.1=c := by
    constructor
    · rintro ⟨a,za,h⟩
      have e := no_mixed_old_two_chain_same sat el bm @nomix wz za (mate (sym wz)) (mate za)
        ((coreLow_iff wz.2.2).mpr zl)
      exact e.trans h
    · exact fun h => ⟨w,sym wz,h⟩
  change (if LowAt B z then decide (∃ a,B z a ∧ a.1=c) else z.1==c)=(w.1==c)
  by_cases h : w.1=c
  · simp [zl,h,paint.mpr h]
  · have r : ¬∃ a,B z a ∧ a.1=c := fun e => h (paint.mp e)
    simp [zl,r,h]

noncomputable def residueBlockParity {k n : Nat} (G : HostSubgraph k n) (A : CoreV k n → Prop)
    (c : Fin k) (z : CoreV k n) : Bool :=
  Bool.xor (residueOwnerSide G A c z) (coreHigh G A z)

theorem residue_cubic_block_bipartite {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 4≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    (nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v →
      Induced G.adj A u v → LowAt (Induced G.adj A) z →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False)
    {c d : Fin k} (two : ∀ z,coreHigh G A z=true → z.1=c ∨ z.1=d)
    {a b : CoreV k n} (ab : Induced G.adj A a b) :
    Alternates (Induced G.adj A) (residueBlockParity G A c) a b := by
  refine ⟨ab,?_⟩
  have ba : Induced G.adj A b a := ⟨G.symmetric ab.1,ab.2.2,ab.2.1⟩
  have dif := G.partite ab.1
  cases fa : coreHigh G A a <;> cases fb : coreHigh G A b
  · exact False.elim (no_edge_between_lows ex empty ab ((coreLow_iff ab.2.1).mp fa)
      ((coreLow_iff ab.2.2).mp fb))
  · unfold residueBlockParity
    rw [residue_owner_high fb,residue_owner_low sat el bm ex empty @nomix ba ((coreLow_iff ab.2.1).mp fa),fa,fb]
    cases (b.1==c) <;> decide
  · unfold residueBlockParity
    rw [residue_owner_high fa,residue_owner_low sat el bm ex empty @nomix ab ((coreLow_iff ab.2.2).mp fb),fa,fb]
    cases (a.1==c) <;> decide
  · unfold residueBlockParity
    rw [residue_owner_high fa,residue_owner_high fb,fa,fb]
    rcases two a fa with ac|ad <;> rcases two b fb with bc|bd
    · exact False.elim (dif (ac.trans bc.symm))
    · have nc : b.1≠c := fun e => dif (ac.trans e.symm)
      simp [ac,nc,Bool.xor]
    · have nc : a.1≠c := fun e => dif (e.trans bc.symm)
      simp [bc,nc,Bool.xor]
    · exact False.elim (dif (ad.trans bd.symm))

theorem residue_cubic_split_mids_same {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 18≤ell) (even : ∃ q,ell=2*q)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    (nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v →
      Induced G.adj A u v → LowAt (Induced G.adj A) z →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False)
    {c d : Fin k} (two : ∀ z,coreHigh G A z=true → z.1=c ∨ z.1=d)
    {w a b : CoreV k n} (wa : Induced G.adj A w a) (wb : Induced G.adj A w b)
    (al : LowAt (Induced G.adj A) a) (bl : LowAt (Induced G.adj A) b)
    (deg : degreeAt (edgeInsideList es A) w=3) : a.1=b.1 := by
  have eq : residueBlockParity G A c a=residueBlockParity G A c b := by
    unfold residueBlockParity
    rw [residue_owner_low sat (by omega) bm ex empty @nomix wa al,
      residue_owner_low sat (by omega) bm ex empty @nomix wb bl,
      (coreLow_iff wa.2.2).mpr al,(coreLow_iff wb.2.2).mpr bl]
  exact residue_cubic_same_parity_neighbors sat (by omega) bm even ex (residueBlockParity G A c)
    (fun ab => residue_cubic_block_bipartite sat (by omega) bm ex empty @nomix two ab) wa wb eq deg

#print axioms residue_owner_high
#print axioms residue_owner_low
#print axioms residue_cubic_block_bipartite
#print axioms residue_cubic_split_mids_same
end LowerPath
end LongCyclePartite

