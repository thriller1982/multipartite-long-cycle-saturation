import LowerResidueTwoSingleLongDirect

namespace LongCyclePartite
namespace LowerPath
open FlowerBase.InsertPath (picked)

namespace Skeleton

theorem single_long_two_chain_exit_forces_direct {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (th : ell=2*(highListOf G A vs).length)
    (one : (doubleEdges G A es).length=1)
    {v u b l : CoreV k n} (vu : Induced G.adj A v u)
    (vl : Induced G.adj A v l) (lb : Induced G.adj A l b)
    (lp : NeighborPair (Induced G.adj A) l v b)
    (vm : v∈highListOf G A vs) (um : u∈highListOf G A vs) (bm' : b∈highListOf G A vs)
    (bu : b≠u) (v2 : degreeAt Q.simpleEdges v=2) (vb : ¬G.adj v b) :
    b.1=v.1 ∧ Induced G.adj A u b ∧
      (∀ t,Contract (Induced G.adj A) (LowAt (Induced G.adj A)) v t → t=u ∨ t=b) := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  let R := Contract B (LowAt B)
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have ll : LowAt B l := ⟨v,b,sym vl,lb,lp⟩
  have eq : v.1=b.1 :=
    degree_two_pair_same_part_in @sym (fun e => e.1) sat (by omega) vl lb vb lp
      (maximal_robust_captures G.symmetric bm vl.2.1 lb.2.2)
  have vuNe : v≠u := fun e => G.partite vu.1 (congrArg Prod.fst e)
  have vh := (mem_high_list.mp vm).2.2
  have uh := (mem_high_list.mp um).2.2
  have bh := (mem_high_list.mp bm').2.2
  have Rvu : R v u := ⟨vh,uh,vuNe,Or.inl vu⟩
  have Rvb : R v b := ⟨vh,bh,lp.1,Or.inr (Or.inl ⟨l,ll,vl,lb⟩)⟩
  have ports := simple_two_exhaust Q v2 Rvu Rvb bu.symm
  refine ⟨eq.symm,?_,ports⟩
  have diff : u.1≠b.1 := fun e => G.partite vu.1 (eq.trans e.symm)
  refine ⟨?_,vu.2.2,lb.2.2⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨p,pn,_,_,_,_,_,cover,_,old,ph,pt⟩ :=
    single_long_old_witness sat el bm vn all ex big th one um bm' diff miss
  let q := p.filter (coreHigh G A)
  have qn : q.Nodup := pn.filter _
  have nd : X.Nodup := (inside_nd vn A).filter _
  have symQ : ∀ {x y}, (picked p x y=true ∧ B x y) → (picked p y x=true ∧ B y x) :=
    fun e => ⟨path_picked_symmetric e.1,sym e.2⟩
  have ch := forced_three_vertex_path qn ph pt bu.symm (cover v vm) vuNe lp.1
    (fun yy sel => ports yy (projected_forget (path_picked_adjacency (contract_symm @symQ) old sel)))
  have s1 := sub_length_left_nodup qn (fun {z} m => ch z m)
  have s2 := sub_length_left_nodup nd (fun {z} m => cover z m)
  change X.length≤q.length at s2
  change q.length≤3 at s1
  change ell=2*X.length at th
  omega

theorem single_long_fourth_port {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    {u r q v b : CoreV k n} (ur : Induced G.adj A u r) (rq : Induced G.adj A r q)
    (qv : Induced G.adj A q v) (uv : Induced G.adj A u v) (ub : Induced G.adj A u b)
    (rl : LowAt (Induced G.adj A) r) (ql : LowAt (Induced G.adj A) q)
    (rp : NeighborPair (Induced G.adj A) r u q) (qp : NeighborPair (Induced G.adj A) q r v)
    (uh : ¬LowAt (Induced G.adj A) u) (vh : ¬LowAt (Induced G.adj A) v)
    (bh : ¬LowAt (Induced G.adj A) b) (bv : b≠v) (bu : b≠u)
    (one : doubleEdges G A es=[(r,q)] ∨ doubleEdges G A es=[(q,r)])
    (vports : ∀ t,Contract (Induced G.adj A) (LowAt (Induced G.adj A)) v t → t=u ∨ t=b)
    (u4 : Q.jointDegree u=4) :
    ∃ c t, A c ∧ ¬LowAt (Induced G.adj A) c ∧ c≠u ∧ c≠v ∧ c≠b ∧
      Arm (Induced G.adj A) u c t ∧
      ∀ x,Induced G.adj A u x → x=v ∨ x=r ∨ x=b ∨ x=t := by
  let B := Induced G.adj A
  let R := Contract B (LowAt B)
  let X := highListOf G A vs
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have nd : X.Nodup := (inside_nd vn A).filter _
  have vm : v∈X := mem_high_list.mpr ⟨all _,uv.2.2,vh⟩
  have um : u∈X := mem_high_list.mpr ⟨all _,uv.2.1,uh⟩
  have uvNe : u≠v := fun e => G.partite uv.1 (congrArg Prod.fst e)
  have estate : ∃ c, R u c ∧ c≠v ∧ c≠b := by
    apply Classical.byContradiction
    intro no
    obtain ⟨o,om,on⟩ := exists_outside_roster (r:=[u,v,b]) nd
      (by change 3 < (highListOf G A vs).length; omega)
    have rob := actual_contracted_robust sat (by omega) bm (inside_nd vn A)
      (fun _ m => (inside_mem.mp m).2) big
    exact robust_closed_after_delete (S:=fun t=>t=u ∨ t=v) rob
      ⟨uv.2.1,uh⟩ (mem_high_list.mp om).2 bu.symm (fun e=>on (by simp [e]))
      (Or.inl rfl) (fun h=>h.elim (fun e=>on (by simp [e])) (fun e=>on (by simp [e])))
      (by
        intro i j ij edge jb
        rcases ij with rfl|rfl
        · by_cases jv : j=v
          · exact Or.inr jv
          · exact False.elim (no ⟨j,edge.1,jv,jb⟩)
        · exact Or.inl ((vports j edge.1).resolve_right jb))
  obtain ⟨c,rc,cv,cb⟩ := estate
  have cu := rc.2.2.1.symm
  have ch := rc.2.1
  have nc : ∃ t, B u t ∧ A c ∧ Arm B u c t := by
    rcases rc.2.2.2 with uc|⟨t,tl,ut,tc⟩|⟨t,w,tl,wl,ut,tw,wc⟩
    · exact ⟨c,uc,uc.2.2,Or.inl ⟨rfl,uc⟩⟩
    · exact ⟨t,ut,tc.2.2,Or.inr ⟨tl,ut,tc,pair_of_low_ends tl (sym ut) tc cu.symm⟩⟩
    · rcases unique_low_low_pair ex one tw tl wl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact False.elim ((qp.2 c wc).elim (fun h=> ch (h.symm ▸ rl)) cv)
      · exact False.elim ((qp.2 u (sym ut)).elim (fun h=> uh (h.symm ▸ rl)) uvNe)
  obtain ⟨t,ut,ca,arm⟩ := nc
  have tv : t≠v := by
    intro e
    cases arm with
    | inl h => exact cv (h.1.symm.trans e)
    | inr h => exact vh (e ▸ h.1)
  have tb : t≠b := by
    intro e
    cases arm with
    | inl h => exact cb (h.1.symm.trans e)
    | inr h => exact bh (e ▸ h.1)
  have tr : t≠r := by
    intro e
    cases arm with
    | inl h => exact ch ((h.1.symm.trans e).symm ▸ rl)
    | inr h =>
      have e' : B r c := e ▸ h.2.2.1
      exact (rp.2 c e').elim cu (fun h=>ch (h.symm ▸ ql))
  have vr : v≠r := fun e=>vh (e.symm ▸ rl)
  have rb : r≠b := fun e=>bh (e ▸ rl)
  have udeg : degreeAt (edgeInsideList es A) u=4 := (Q.degreeAdd u um).trans u4
  have cap := block_neighbors_roster (A:=A) ex (x:=u) (L:=[v,r,b,t])
    (by simp [vr,bv.symm,rb,tv.symm,tr.symm,tb.symm])
    (by intro x xm; simp at xm; rcases xm with rfl|rfl|rfl|rfl <;> assumption)
    (by simp [udeg])
  exact ⟨c,t,ca,ch,cu,cv,cb,arm,by simpa using cap⟩

#print axioms single_long_two_chain_exit_forces_direct
#print axioms single_long_fourth_port
end Skeleton
end LowerPath
end LongCyclePartite


