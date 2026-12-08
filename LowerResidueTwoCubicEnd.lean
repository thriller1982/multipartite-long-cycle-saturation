import LowerResidueTwoCubicParity

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton

theorem residue_zero_cubic_split_impossible {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (hk : 3≤k) (hn : 0<n)
    (bm : MaximalRobust G.adj A) (has : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    (tight : 2*(highListOf G A vs).length=ell+2) (even : ∃ q,ell=2*q)
    (rank : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length)
    (big : 5≤(insideList vs A).length)
    (cube : ∀ w∈highListOf G A vs,Q.jointDegree w=3)
    (nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v → Induced G.adj A u v →
      LowAt (Induced G.adj A) z → ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False)
    {x y : CoreV k n} (xm : x∈highListOf G A vs) (ym : y∈highListOf G A vs)
    (xy : x.1≠y.1) (miss : ¬G.adj x y) : False := by
  let B := Induced G.adj A
  let f := coreHigh G A
  let c := x.1
  let d := y.1
  let side := residueOwnerSide G A c
  let paint := residueBlockParity G A c
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have two (w) (wh : f w=true) : w.1=c ∨ w.1=d :=
    residue_cubic_old_two_colors sat el bm vn all ex empty tight big @nomix xm ym xy miss w
      (mem_high_list.mpr ⟨all w,(coreHigh_iff.mp wh).1,(coreHigh_iff.mp wh).2⟩)
  have fhigh {a b} (ab : B a b) (al : LowAt B a) : f b=true := by
    cases bf : f b
    · exact False.elim (no_edge_between_lows ex empty ab al ((coreLow_iff ab.2.2).mp bf))
    · rfl
  have deg {w} (wh : f w=true) : degreeAt (edgeInsideList es A) w=3 := by
    have wro := (coreHigh_iff.mp wh)
    have wmem := mem_high_list.mpr ⟨all w,wro.1,wro.2⟩
    exact (Q.degreeAdd w wmem).trans (cube w wmem)
  have low_side {a b} (ab : B a b) (bl : LowAt B b) : side a=side b :=
    (residue_owner_high (fhigh (sym ab) bl)).trans
      (residue_owner_low sat (by omega) bm ex empty @nomix ab bl).symm
  have alt {a b} (ab : B a b) : Alternates B paint a b :=
    residue_cubic_block_bipartite sat (by omega) bm ex empty @nomix two ab
  have preserve_at_old {p a b} (pa : B p a) (pb : B p b) (al : LowAt B a) (bl : LowAt B b) :
      a.1=b.1 :=
    residue_cubic_split_mids_same sat el even bm ex empty @nomix two pa pb al bl (deg (fhigh (sym pa) al))
  have crossed_port {p v z} (pv : B p v) (pz : B p z) (zl : LowAt B z) :
      z.1=v.1 := by
    have eq : paint z=paint v := by
      have h1 := (alt pv).2
      have h2 := (alt pz).2
      cases hp : paint p <;> cases hz : paint z <;> cases hv : paint v <;> simp_all
    exact residue_cubic_same_parity_neighbors sat (by omega) bm even ex paint @alt pz pv eq
      (deg (fhigh (sym pz) zl))
  have loColors {z} (za : A z) (zl : LowAt B z) : z.1=c ∨ z.1=d := by
    apply Classical.byContradiction
    intro third
    let S := fun w : CoreV k n => side w=side z ∧
      ((LowAt B w ∧ w.1=z.1) ∨ (∃ a,B w a ∧ LowAt B a ∧ a.1=z.1))
    have start : S z := ⟨rfl,Or.inl ⟨zl,rfl⟩⟩
    have close {a b} (ab : B a b) (ain : S a) : S b := by
      rcases ain.2 with ⟨al,az⟩|⟨m,am,ml,mz⟩
      · exact ⟨(low_side (sym ab) al).trans ain.1,Or.inr ⟨a,sym ab,al,az⟩⟩
      · by_cases bl : LowAt B b
        · exact ⟨(low_side ab bl).symm.trans ain.1,
            Or.inl ⟨bl,(preserve_at_old ab am bl ml).trans mz⟩⟩
        · have bh : f b=true := coreHigh_iff.mpr ⟨ab.2.2,bl⟩
          have e := crossed_port ab am ml
          exact False.elim (third ((two b bh).imp (fun h => mz.symm.trans (e.trans h))
            (fun h => mz.symm.trans (e.trans h))))
    have xa := (mem_high_list.mp xm).2
    have ya := (mem_high_list.mp ym).2
    have xs : side x=true := by
      change residueOwnerSide G A c x=true
      rw [residue_owner_high (coreHigh_iff.mpr xa)]
      simp [c]
    have ys : side y=false := by
      change residueOwnerSide G A c y=false
      rw [residue_owner_high (coreHigh_iff.mpr ya)]
      have yc : y.1≠x.1 := fun h => xy h.symm
      simp [c,yc]
    have outside : ∃ w,A w ∧ ¬S w := by
      cases hz : side z
      · exact ⟨x,xa.1,fun s => Bool.noConfusion (xs.symm.trans (s.1.trans hz))⟩
      · exact ⟨y,ya.1,fun s => Bool.noConfusion (ys.symm.trans (s.1.trans hz))⟩
    obtain ⟨w,wa,wn⟩ := outside
    obtain ⟨q,qm,qn⟩ := exists_outside_roster (r:=[z,w]) (inside_nd vn A)
      (by change 2 < (insideList vs A).length; omega)
    exact robust_closed_after_delete (S:=S) bm.1 (d:=q) za wa
      (fun e => qn (by simp [e.symm])) (fun e => qn (by simp [e.symm])) start wn
      (by intro a b ina ab nd; exact close ab ina)
  apply two_color_exact_rank_impossible sat el hk hn bm has vn all ex rank (c:=c) (d:=d) _ even
  intro w wa
  by_cases wl : LowAt B w
  · exact loColors wa wl
  · exact two w (coreHigh_iff.mpr ⟨wa,wl⟩)

#print axioms residue_zero_cubic_split_impossible
end Skeleton
end LowerPath
end LongCyclePartite


