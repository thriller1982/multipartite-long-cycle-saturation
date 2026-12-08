import LowerResidueTwoTrace

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton
open FlowerBase.InsertPath (picked)

variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

theorem residue_zero_cubic_mixed_impossible (Q : Skeleton G A vs es) {s : Nat}
    (sat : saturated G (4*s+2)) (hs : 4≤s) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    (N : (highListOf G A vs).length=2*s+2)
    (three : ∀ x∈highListOf G A vs,Q.jointDegree x=3)
    {u z v : CoreV k n} (uz : Induced G.adj A u z) (zv : Induced G.adj A z v)
    (uv : Induced G.adj A u v) (zl : LowAt (Induced G.adj A) z)
    (uh : ¬LowAt (Induced G.adj A) u) (vh : ¬LowAt (Induced G.adj A) v) : False := by
  classical
  let X := highListOf G A vs
  change X.length=2*s+2 at N
  let B := Induced G.adj A
  let R := Contract B (LowAt B)
  have nd : X.Nodup := (inside_nd vn A).filter _
  have el : 18≤4*s+2 := by omega
  have um : u∈X := mem_high_list.mpr ⟨all _,uz.2.1,uh⟩
  have vm : v∈X := mem_high_list.mpr ⟨all _,zv.2.2,vh⟩
  have uvNe : u≠v := fun e => G.partite uv.1 (congrArg Prod.fst e)
  have zpair : NeighborPair B z u v := by
    obtain ⟨a,b,za,zb,cap⟩ := zl
    have symUz : B z u := ⟨G.symmetric uz.1,uz.2.2,uz.2.1⟩
    refine ⟨uvNe,?_⟩
    intro w e
    rcases neighbors_exhaust cap symUz zv uvNe with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact cap.2 w e
    · exact (cap.2 w e).symm
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have rs : ∀ {a b}, R a b → R b a := contract_symm @sym
  have uvR : R u v := ⟨uh,vh,uvNe,Or.inl uv⟩
  obtain ⟨u0,v0⟩ := mixed_bundle_positive Q empty uz zv uv zl uh vh
  have m2 := Q.simple_min_two sat (by omega) bm vn size five
  have hu3 := three u um
  have hv3 := three v vm
  unfold jointDegree at hu3 hv3
  have ud : degreeAt Q.simpleEdges u=2 := by have g:=m2 u um; omega
  have vd : degreeAt Q.simpleEdges v=2 := by have g:=m2 v vm; omega
  obtain ⟨a,c,au,av,aa,ah,cv,cz,uc,armA,capU⟩ :=
    short_mixed_arm sat (by omega) bm vn all size five ex Q empty uz zv uv zl uh vh ud (by omega)
  obtain ⟨b,d,bv,bu,ba,bh,du,dz,vd0,armB,capV⟩ :=
    short_mixed_arm sat (by omega) bm vn all size five ex Q empty (sym zv) (sym uz) (sym uv) zl vh uh vd (by omega)
  have am : a∈X := mem_high_list.mpr ⟨all _,aa,ah⟩
  have bM : b∈X := mem_high_list.mpr ⟨all _,ba,bh⟩
  have uaR : R u a := arm_contract armA uh ah au.symm
  have vbR : R v b := arm_contract armB vh bh bv.symm
  have uports := simple_two_exhaust Q ud uvR uaR av.symm
  have vports := simple_two_exhaust Q vd (rs uvR) vbR bu.symm
  have ab : a≠b := by
    intro same
    obtain ⟨q,qm,qn⟩ := exists_outside_roster (r:=[a,u,v]) nd (by simp; omega)
    have qa : q≠a := fun h => qn (by simp [h])
    have iq := (mem_high_list.mp qm).2
    have rob := actual_contracted_robust sat (by omega) bm (inside_nd vn A)
      (fun _ m => (inside_mem.mp m).2) size
    exact robust_closed_after_delete (S:=fun t => t=u ∨ t=v) rob
      ⟨uz.2.1,uh⟩ iq au.symm qa (Or.inl rfl)
      (by intro h; rcases h with h|h <;> exact qn (by simp [h]))
      (by
        intro i j m edge ja
        rcases m with rfl|rfl
        · exact Or.inr ((uports j edge.1).resolve_right ja)
        · exact Or.inl ((vports j edge.1).resolve_right (fun h => ja (h.trans same.symm))))
  have tight : 2*X.length+(doubleEdges G A es).length≤4*s+2+2 := by
    have nn : X.length=2*s+2 := N
    rw [empty]; simp; omega
  have same_color_of_locked {u' a' v' : CoreV k n}
      (um' : u'∈X) (am' : a'∈X) (vm' : v'∈X)
      (ua' : u'≠a') (uv' : u'≠v') (av' : a'≠v')
      (ports : ∀ x,R u' x→x=a'∨x=v') (missing : ¬G.adj a' v') :
      a'.1=v'.1 := by
    by_cases diff : a'.1=v'.1
    · exact diff
    · exfalso
      obtain ⟨p,pn,pc,ph,pt,pl,cost,cover,old,oh,ot⟩ :=
        actual_project_old_ends sat (by omega) bm vn all size ex tight am' vm' diff missing
      let q := p.filter (coreHigh G A)
      have qn : q.Nodup := pn.filter _
      have symQ : ∀ {x y}, (picked p x y=true ∧ B x y) → (picked p y x=true ∧ B y x) :=
        fun e => ⟨path_picked_symmetric e.1,sym e.2⟩
      have ch := forced_three_vertex_path qn oh ot av' (cover u' um') ua' uv'
        (fun yy sel => ports yy (projected_forget (path_picked_adjacency (contract_symm @symQ) old sel)))
      have s1 := sub_length_left_nodup qn (fun {z} m => ch z m)
      have s2 := sub_length_left_nodup nd (fun {z} m => cover z m)
      change X.length≤q.length at s2
      change q.length≤3 at s1
      omega
  have nAv : ¬G.adj a v := by
    intro g
    have e : R v a := ⟨vh,ah,av.symm,Or.inl ⟨G.symmetric g,zv.2.2,aa⟩⟩
    exact (vports a e).elim au ab
  have nBu : ¬G.adj b u := by
    intro g
    have e : R u b := ⟨uh,bh,bu.symm,Or.inl ⟨G.symmetric g,uz.2.1,ba⟩⟩
    exact (uports b e).elim bv ab.symm
  have aV := same_color_of_locked um am vm au.symm uvNe av (fun x h => (uports x h).symm) nAv
  have bU := same_color_of_locked vm bM um bv.symm uvNe.symm bu (fun x h => (vports x h).symm) nBu
  have auColor : u.1≠a.1 := fun e => G.partite uv.1 (e.trans aV)
  have vbColor : v.1≠b.1 := fun e => G.partite uv.1 (bU.symm.trans e.symm)
  have aC := cross_old_arm_root sat el bm capU armA av (fun e => ah (e.symm ▸ zl)) auColor
  have bD := cross_old_arm_root sat el bm capV armB bu (fun e => bh (e.symm ▸ zl)) vbColor
  have capU' : ∀ t,B u t → t=v∨t=z∨t=a := by
    intro t e
    simpa [←aC] using capU t e
  have capV' : ∀ t,B v t → t=u∨t=z∨t=b := by
    intro t e
    simpa [←bD] using capV t e
  have complete_outside : ∀ x∈X, ∀ y∈X,x≠u → x≠v → y≠u → y≠v → x.1≠y.1 → G.adj x y := by
    intro x xm y ym xu xv yu yv diff
    by_cases e : G.adj x y
    · exact e
    · exfalso
      obtain ⟨p,pn,pc,ph,pt,pl,cost,cover,old,oh,ot⟩ :=
        actual_project_old_ends sat (by omega) bm vn all size ex tight xm ym diff e
      let q := p.filter (coreHigh G A)
      have qn : q.Nodup := pn.filter _
      have symQ : ∀ {x y}, (picked p x y=true ∧ B x y) → (picked p y x=true ∧ B y x) :=
        fun e => ⟨path_picked_symmetric e.1,sym e.2⟩
      have qc : ∀ {r l}, picked q r l=true →
          Contract (fun a b => picked p a b=true ∧ B a b) (fun z => coreHigh G A z=false) r l :=
        fun e => path_picked_adjacency (contract_symm @symQ) old e
      have up := internal_path_two_of_roster qn oh ot (cover u um) xu.symm yu.symm av.symm
        (fun l e => uports l (projected_forget (qc e)))
      have vp := internal_path_two_of_roster qn oh ot (cover v vm) xv.symm yv.symm bu.symm
        (fun l e => vports l (projected_forget (qc e)))
      have realUA := projected_unique_arm_direct ex empty capU' zpair ah vh au av (qc up.2)
      have zPairRev : NeighborPair B z v u := ⟨zpair.1.symm,fun w e => (zpair.2 w e).symm⟩
      have realVB := projected_unique_arm_direct ex empty capV' zPairRev bh uh bv bu (qc vp.2)
      have hU := coreHigh_iff.mpr (mem_high_list.mp um).2
      have hV := coreHigh_iff.mpr (mem_high_list.mp vm).2
      have hA := coreHigh_iff.mpr (mem_high_list.mp am).2
      have hB := coreHigh_iff.mpr (mem_high_list.mp bM).2
      have two := two_direct_steps_cost pn realUA realVB
        (fun z => z.elim (fun m => uvNe m.1) (fun m => bu m.1.symm)) hU hA hV hB
      rw [empty] at cost
      change X.length=2*s+2 at N
      change countDirect (coreHigh G A) p+(4*s+2)+1≤2*X.length+0 at cost
      omega
  let Y := (X.erase u).erase v
  have ndY : Y.Nodup := (nd.erase _).erase _
  have vl : v∈X.erase u := (List.mem_erase_of_ne uvNe.symm).mpr vm
  have Ylen : Y.length+2=X.length := by
    change ((X.erase u).erase v).length+2=X.length
    rw [List.length_erase_of_mem vl,List.length_erase_of_mem um]
    have five' : 5≤X.length := five
    omega
  have toY {x} (xm : x∈X) (xu : x≠u) (xv : x≠v) : x∈Y :=
    (List.mem_erase_of_ne xv).mpr ((List.mem_erase_of_ne xu).mpr xm)
  have fromY {x} (m : x∈Y) : x∈X ∧ x≠u ∧ x≠v := by
    have h := (nd.erase u).mem_erase_iff.mp m
    have g := nd.mem_erase_iff.mp h.2
    exact ⟨g.2,g.1,h.1⟩
  let shade := fun x : CoreV k n => x.1==a.1
  let J := Y.filter shade
  let K := Y.filter (fun x => !shade x)
  have abColor : a.1≠b.1 := fun e => G.partite uv.1 (bU.symm.trans (e.symm.trans aV))
  have k3 : K.length≤3 := by
    have l := Q.cross_direct_simple_degree (ndY.filter _) ah aa (L:=K) (by
      intro x m
      obtain ⟨xy,co⟩ := List.mem_filter.mp m
      obtain ⟨xd,xu,xv⟩ := fromY xy
      have c : x.1≠a.1 := fun eq => by simp [shade,eq] at co
      have inA := (mem_high_list.mp xd).2
      exact ⟨inA.1,inA.2,complete_outside a am x xd au av xu xv c.symm⟩)
    have b := three a am
    unfold jointDegree at b
    omega
  have j3 : J.length≤3 := by
    have l := Q.cross_direct_simple_degree (ndY.filter _) bh ba (L:=J) (by
      intro x m
      obtain ⟨xy,co⟩ := List.mem_filter.mp m
      obtain ⟨xd,xu,xv⟩ := fromY xy
      have c : x.1=a.1 := beq_iff_eq.mp co
      have inA := (mem_high_list.mp xd).2
      exact ⟨inA.1,inA.2,complete_outside b bM x xd bu bv xu xv (fun h => abColor (c.symm.trans h.symm))⟩)
    have a := three b bM
    unfold jointDegree at a
    omega
  have balance := sum_partition_roster Y (fun _ => 1) shade
  change (J.map (fun _ => 1)).sum+(K.map (fun _ => 1)).sum=(Y.map (fun _ => 1)).sum at balance
  simp only [sum_const_roster,Nat.one_mul] at balance
  have nn : X.length=2*s+2 := N
  omega

#print axioms residue_zero_cubic_mixed_impossible
end Skeleton
end LowerPath
end LongCyclePartite
