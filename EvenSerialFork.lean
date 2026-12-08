import EvenSerialPorts

namespace LongCyclePartite
namespace LowerPath

theorem serial_double_fork_impossible {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 16≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {a c u z p v q t w : CoreV k n}
    (uz : Induced G.adj A u z) (zp : Induced G.adj A z p)
    (pv : Induced G.adj A p v) (uv : Induced G.adj A u v)
    (vq : Induced G.adj A v q) (qt : Induced G.adj A q t)
    (tw : Induced G.adj A t w) (vw : Induced G.adj A v w)
    (au : a≠u) (av : a≠v) (aw : a≠w) (uvne : u≠v) (uw : u≠w) (vwne : v≠w)
    (aa : A a) (ha : ¬LowAt (Induced G.adj A) a) (hw : ¬LowAt (Induced G.adj A) w)
    (cv : c≠v)
    (arm : Arm (Induced G.adj A) u a c)
    (capU : ∀ x, Induced G.adj A u x → x=v ∨ x=z ∨ x=c)
    (capV : ∀ x, Induced G.adj A v x → x=u ∨ x=p ∨ x=w ∨ x=q)
    (dz : NeighborPair (Induced G.adj A) z u p)
    (dp : NeighborPair (Induced G.adj A) p z v)
    (dq : NeighborPair (Induced G.adj A) q v t)
    (dt : NeighborPair (Induced G.adj A) t q w)
    (noV : ¬G.adj a v) (noW : ¬G.adj a w) : False := by
  let B := Induced G.adj A
  let I := [a,u,z,p,v,c]
  let J := [a,u,z,p,v,q,t,w,c]
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have bi : ∀ {i j}, B i j → i∈I → j∉I → i=a ∨ i=v := by
    intro i j e im jm
    simp [I] at im
    rcases im with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · rcases capU j e with f|f|f <;> exact False.elim (jm (by simp [I,f]))
    · rcases dz.2 j e with f|f <;> exact False.elim (jm (by simp [I,f]))
    · rcases dp.2 j e with f|f <;> exact False.elim (jm (by simp [I,f]))
    · exact Or.inr rfl
    · rcases arm with ⟨f,_⟩|⟨_,_,_,defc⟩
      · exact Or.inl f
      · rcases defc.2 j e with f|f <;> exact False.elim (jm (by simp [I,f]))
  have bj : ∀ {i j}, B i j → i∈J → j∉J → i=a ∨ i=w := by
    intro i j e im jm
    simp [J] at im
    rcases im with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · rcases capU j e with f|f|f <;> exact False.elim (jm (by simp [J,f]))
    · rcases dz.2 j e with f|f <;> exact False.elim (jm (by simp [J,f]))
    · rcases dp.2 j e with f|f <;> exact False.elim (jm (by simp [J,f]))
    · rcases capV j e with f|f|f|f <;> exact False.elim (jm (by simp [J,f]))
    · rcases dq.2 j e with f|f <;> exact False.elim (jm (by simp [J,f]))
    · rcases dt.2 j e with f|f <;> exact False.elim (jm (by simp [J,f]))
    · exact Or.inr rfl
    · rcases arm with ⟨f,_⟩|⟨_,_,_,defc⟩
      · exact Or.inl f
      · rcases defc.2 j e with f|f <;> exact False.elim (jm (by simp [J,f]))
  have avw : a.1=v.1 ∧ a.1=w.1 := by
    rcases arm with ⟨_,ua⟩|⟨lc,uc,ca,_⟩
    · refine ⟨?_,?_⟩
      · exact two_port_missing_same_part sat bm aa pv.2.2 (I:=I) (r:=[u])
          (by simp [I]) (by simp [I]) (fun h => bi h) (by simp) (by simp [au])
          (by simp [uvne.symm]) ⟨sym ua,uv,trivial⟩ (by simp [I])
          (by omega) (by simp [I]; omega) noV
      · exact two_port_missing_same_part sat bm aa tw.2.2 (I:=J) (r:=[u,v])
          (by simp [J]) (by simp [J]) (fun h => bj h) (by simp [uvne])
          (by simp [au,av]) (by simp [uw.symm,vwne.symm]) ⟨sym ua,uv,vw,trivial⟩
          (by simp [J]) (by omega) (by simp [J]; omega) noW
    · have ac : a≠c := fun e => ha (e.symm ▸ lc)
      have cw : c≠w := fun e => hw (e ▸ lc)
      have cu : c≠u := fun h => G.partite uc.1 (congrArg Prod.fst h.symm)
      refine ⟨?_,?_⟩
      · exact two_port_missing_same_part sat bm aa pv.2.2 (I:=I) (r:=[c,u])
          (by simp [I]) (by simp [I]) (fun h => bi h) (by simp [cu]) (by simp [ac,au])
          (by simp [cv.symm,uvne.symm]) ⟨sym ca,sym uc,uv,trivial⟩ (by simp [I])
          (by omega) (by simp [I]; omega) noV
      · exact two_port_missing_same_part sat bm aa tw.2.2 (I:=J) (r:=[c,u,v])
          (by simp [J]) (by simp [J]) (fun h => bj h) (by simp [cv,cu,uvne])
          (by simp [ac,au,av]) (by simp [cw.symm,uw.symm,vwne.symm])
          ⟨sym ca,sym uc,uv,vw,trivial⟩ (by simp [J]) (by omega) (by simp [J]; omega) noW
  exact G.partite vw.1 (avw.1.symm.trans avw.2)

#print axioms serial_double_fork_impossible
end LowerPath
end LongCyclePartite