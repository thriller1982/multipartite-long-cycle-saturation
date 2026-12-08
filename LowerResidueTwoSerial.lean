import LowerResidueTwoCorridor

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton

variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

theorem double_at (Q : Skeleton G A vs es) {e : CoreV k n×CoreV k n}
    (em : e∈doubleEdges G A es) {v : CoreV k n}
    (vm : v=(Q.residueEnds e).1 ∨ v=(Q.residueEnds e).2)
    (low1 : Q.residueRank (Q.residueEnds e).1<2)
    (low2 : Q.residueRank (Q.residueEnds e).2<2)
    (all : ∀ x,x∈vs) :
    ∃ u, u∈highListOf G A vs ∧ Q.residueRank u<2 ∧
      EdgeEq v u (Q.get (.double e)).pair ∧ Induced G.adj A v u ∧ v≠u := by
  let j := Q.get (.double e)
  have jm := Q.extraSub _ (Q.doubleIn e.1 e.2 em)
  have ds := Q.sound _ jm
  have d : Induced G.adj A j.a j.b := by
    have h {f} (z : LocalThread (Induced G.adj A) (.double e) f) :
        Induced G.adj A f.a f.b := by cases z; assumption
    exact h ds
  have h := localThread_high ds
  have ne := localThread_distinct ds
  have r (u : CoreV k n) (eq : u=(Q.residueEnds e).1 ∨ u=(Q.residueEnds e).2) :
      Q.residueRank u<2 := eq.elim (fun p => p.symm ▸ low1) (fun p => p.symm ▸ low2)
  rcases (residue_touch (Q:=Q)).mp vm with vA|vB
  · have bu : Q.residueRank j.b<2 := r _ ((residue_touch (Q:=Q)).mpr (Or.inr rfl))
    have hi : j.b∈highListOf G A vs := mem_high_list.mpr ⟨all _,d.2.2,h.2⟩
    exact ⟨j.b,hi,bu,Or.inl ⟨vA,rfl⟩,vA.symm ▸ d,fun q => ne (vA.symm.trans q)⟩
  · have au : Q.residueRank j.a<2 := r _ ((residue_touch (Q:=Q)).mpr (Or.inl rfl))
    have hi : j.a∈highListOf G A vs := mem_high_list.mpr ⟨all _,d.2.1,h.1⟩
    have rev : Induced G.adj A j.b j.a := ⟨G.symmetric d.1,d.2.2,d.2.1⟩
    exact ⟨j.a,hi,au,Or.inr ⟨vB,rfl⟩,vB.symm ▸ rev,fun q => ne (q.symm.trans vB)⟩

theorem residue_serial_bundle (Q : Skeleton G A vs es)
    {ell : Nat} (sat : saturated G ell) (el : 18≤ell)
    (bm : MaximalRobust G.adj A) (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    {e f : CoreV k n×CoreV k n} {v : CoreV k n}
    (em : e∈doubleEdges G A es) (fm : f∈doubleEdges G A es)
    (vOne : Q.residueRank v=1)
    (ve : v=(Q.residueEnds e).1 ∨ v=(Q.residueEnds e).2)
    (vf : v=(Q.residueEnds f).1 ∨ v=(Q.residueEnds f).2)
    (e1 : Q.residueRank (Q.residueEnds e).1<2) (e2 : Q.residueRank (Q.residueEnds e).2<2)
    (f1 : Q.residueRank (Q.residueEnds f).1<2) (f2 : Q.residueRank (Q.residueEnds f).2<2) :
    Q.residueEnds e=Q.residueEnds f := by
  classical
  let B := Induced G.adj A
  let R := Contract B (LowAt B)
  let X := highListOf G A vs
  change 5≤X.length at five
  have xnd : X.Nodup := (inside_nd vn A).filter _
  have inX : ∀ x∈X, A x ∧ ¬LowAt B x := fun x h => (mem_high_list.mp h).2
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have rs : ∀ {a b}, R a b → R b a := contract_symm @sym
  obtain ⟨u,um,ulo,ue,vu,vuNe⟩ := Q.double_at em ve e1 e2 all
  obtain ⟨w,wm,wlo,we,vw,vwNe⟩ := Q.double_at fm vf f1 f2 all
  by_cases same : u=w
  · subst w
    exact (endsKey_eq ue).symm.trans (endsKey_eq we)
  have vm : v∈X := mem_high_list.mpr ⟨all _,vu.2.1,by
    have l := localThread_high (Q.sound _ (Q.extraSub _ (Q.doubleIn e.1 e.2 em)))
    rcases ue with ⟨vEq,_⟩|⟨vEq,_⟩
    · exact vEq.symm ▸ l.1
    · exact vEq.symm ▸ l.2⟩
  have vh := inX v vm
  have uh := inX u um
  have wh := inX w wm
  have vuR : R v u := ⟨vh.2,uh.2,vuNe,Or.inl vu⟩
  have vwR : R v w := ⟨vh.2,wh.2,vwNe,Or.inl vw⟩
  have vlow : Q.residueRank v<2 := by omega
  have minU : ∀ r∈X, 2≤degreeAt Q.simpleEdges r := Q.simple_min_two sat (by omega) bm vn size five
  have vd := residue_one_rank (minU _ vm) vlow
  have ud := residue_one_rank (minU _ um) ulo
  have wd := residue_one_rank (minU _ wm) wlo
  have oldIn : ∀ x∈insideList vs A,A x := fun x m => (inside_mem.mp m).2
  have rob := actual_contracted_robust sat (by omega) bm (inside_nd vn A) oldIn size
  have pick : ∀ {x}, x∈X → ∀ y, ∃ a, R x a ∧ a≠y := by
    intro x xm y
    obtain ⟨a,b,ra,rb,ab⟩ := actual_contracted_min_two sat (by omega) bm (inside_nd vn A)
      oldIn size xnd inX (by omega) (inX x xm)
    by_cases ea : a=y
    · exact ⟨b,rb,fun h => ab (ea.trans h.symm)⟩
    · exact ⟨a,ra,ea⟩
  obtain ⟨a,ua,av⟩ := pick um v
  obtain ⟨b,wb,bv⟩ := pick wm v
  have uu := simple_two_exhaust Q ud.1 (rs vuR) ua av.symm
  have vv := simple_two_exhaust Q vd.1 vuR vwR same
  have ww := simple_two_exhaust Q wd.1 (rs vwR) wb bv.symm
  obtain ⟨aw,bu,ab⟩ := serial_run_distinct_ports rob xnd inX five uh vuNe.symm same vwNe
    ua.2.2.1.symm av wb.2.2.1.symm bv ua wb @rs uu vv ww
  have aa : A a := by
    obtain ⟨t,tm,z⟩ := Q.thread_for_contract ua
    have n := localThread_near @sym (Q.whole_sound tm)
    rcases z with ⟨_,y⟩|⟨_,y⟩
    · exact y.symm ▸ n.2.2.1
    · exact y.symm ▸ n.1.2.1
  have nva : ¬G.adj a v := by
    intro e
    have c : R v a := ⟨vh.2,ua.2.1,av.symm,Or.inl ⟨G.symmetric e,vh.1,aa⟩⟩
    exact (vv a c).elim ua.2.2.1.symm aw
  have nwa : ¬G.adj a w := by
    intro e
    have c : R w a := ⟨wh.2,ua.2.1,aw.symm,Or.inl ⟨G.symmetric e,wh.1,aa⟩⟩
    exact (ww a c).elim av ab
  have common := Q.double_direct_common em ue
  have one := Q.two_hop_corridor_color sat el bm (rs ua) (sym vu) vh.2
    (by omega) (fun t e => (uu t e).symm) nva
  have two := Q.three_hop_corridor_color sat el bm (rs ua) (sym vu) vw vh.2 wh.2 same av
    (by simpa [Bool.and_comm] using common) (by omega) (by omega) vv
    (fun t e => (uu t e).symm) nwa
  exact False.elim (G.partite vw.1 (one.symm.trans two))

theorem residue_allocate_actual (Q : Skeleton G A vs es)
    {ell : Nat} (sat : saturated G ell) (el : 18≤ell)
    (bm : MaximalRobust G.adj A) (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (exactE : ExactEdges G es) :
    ∃ assign : CoreV k n×CoreV k n → CoreV k n,
      (∀ e∈doubleEdges G A es, assign e∈highListOf G A vs) ∧
      (∀ e∈doubleEdges G A es, assign e=(Q.get (.double e)).a ∨ assign e=(Q.get (.double e)).b) ∧
      (∀ x∈highListOf G A vs, ResidueTwo.allowed (degreeAt Q.simpleEdges x) (degreeAt Q.extraEdges x)
        (countCharges (doubleEdges G A es) assign x)) := by
  have no := exclude_actual_bad_ports sat (by omega) bm vn all size five exactE Q
  exact Q.residue_allocate_from_serial sat (by omega) bm vn all size five exactE no
    (fun em fm one ve vf e1 e2 f1 f2 => Q.residue_serial_bundle sat el bm vn all size five em fm one ve vf e1 e2 f1 f2)

#print axioms residue_serial_bundle
#print axioms residue_allocate_actual
end Skeleton
end LowerPath
end LongCyclePartite
