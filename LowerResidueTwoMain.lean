import LowerResidueTwoOneLowEnd

namespace LongCyclePartite
namespace LowerPath
namespace Skeleton

theorem residue_one_long_impossible {k n ell : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {es : List (CoreV k n×CoreV k n)}
    {vs : List (CoreV k n)} (Q : Skeleton G A vs es)
    (sat : saturated G ell) (el : 18≤ell) (hk : 3≤k) (hn : 0<n)
    (bm : MaximalRobust G.adj A) (has : HasThree A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (ex : ExactEdges G es)
    (big : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (th : ell=2*(highListOf G A vs).length)
    (rank : (edgeInsideList es A).length+vs.length=(insideList vs A).length+es.length)
    (one : (doubleEdges G A es).length=1)
    (sum : ((highListOf G A vs).map (fun x=>Q.jointDegree x-3)).sum=1) : False := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  obtain ⟨e,de⟩ : ∃ e,doubleEdges G A es=[e] := by
    cases h : doubleEdges G A es with
    | nil => rw [h] at one; cases one
    | cons e t =>
      have kt : t=[] := by simpa [h] using one
      exact ⟨e,by rw [kt]⟩
  have em : e∈doubleEdges G A es := by simp [de]
  let j := Q.get (.double e)
  have dg := Q.single_long_endpoint_degrees sat el bm vn all ex big five sum em
  have shape {r q j} (h : LocalThread B (.double (r,q)) j) :
      B j.a r ∧ B r q ∧ B q j.b ∧ B j.a j.b ∧ LowAt B r ∧ LowAt B q ∧
      ¬LowAt B j.a ∧ ¬LowAt B j.b ∧ j.a≠j.b ∧
        NeighborPair B r j.a q ∧ NeighborPair B q r j.b := by
    cases h with
    | double a b c ne l r ha hb da db sh => exact ⟨a,b,c,sh,l,r,ha,hb,ne,da,db⟩
  have real := Q.sound _ (Q.extraSub _ (Q.doubleIn e.1 e.2 em))
  have actual : LocalThread B (.double (e.1,e.2)) j := real
  obtain ⟨ar,rq,qb,ab,rl,ql,ah,bh,ne,rp,qp⟩ := shape actual
  have orient {u r q v} (ur : B u r) (rq : B r q) (qv : B q v) (uv : B u v)
      (rl : LowAt B r) (ql : LowAt B q) (uh : ¬LowAt B u) (vh : ¬LowAt B v)
      (rp : NeighborPair B r u q) (qp : NeighborPair B q r v)
      (oneE : doubleEdges G A es=[(r,q)] ∨ doubleEdges G A es=[(q,r)])
      (same : EdgeEq v u j.pair) (u4 : Q.jointDegree u=4) (v3 : Q.jointDegree v=3) : False := by
    have vm : v∈X := mem_high_list.mpr ⟨all _,qv.2.2,vh⟩
    have um : u∈X := mem_high_list.mpr ⟨all _,ur.2.1,uh⟩
    have vf := coreHigh_iff.mpr (mem_high_list.mp vm).2
    have uf := coreHigh_iff.mpr (mem_high_list.mp um).2
    obtain ⟨b,l,bv,bu,ba,bh,_,_,vl,arm,cap,v2⟩ :=
      Q.single_long_cubic_port sat el bm vn all ex big five em (sym qv) (sym rq)
        (sym ur) (sym uv) ql rl vh uh same v3
    have bM : b∈X := mem_high_list.mpr ⟨all _,ba,bh⟩
    have bf := coreHigh_iff.mpr (mem_high_list.mp bM).2
    rcases arm with ⟨eq,_⟩|⟨ll,vl,lb,lp⟩
    · subst l
      exact Q.single_long_cubic_direct_impossible sat el hk hn bm has vn all ex big th rank sum
        (sym qv) (sym rq) (sym ur) (sym uv) ql rl vf uf bf
        ⟨qp.1.symm,fun i h=>(qp.2 i h).symm⟩ ⟨rp.1.symm,fun i h=>(rp.2 i h).symm⟩
        oneE.symm u4 cap
    · have vb : ¬G.adj v b := by
        intro e
        exact ((cap b ⟨e,qv.2.2,ba⟩).resolve_left bu).elim
          (fun h=>bh (h.symm ▸ ql)) (fun h=>bh (h.symm ▸ ll))
      obtain ⟨_,ub,vports⟩ := Q.single_long_two_chain_exit_forces_direct sat el bm vn all ex
        big th one (sym uv) vl lb lp vm um bM bu v2 vb
      obtain ⟨c,t,ca,ch,cu,cv,cb,arm,ucap⟩ := Q.single_long_fourth_port sat el bm vn all ex
        big five ur rq qv uv ub rl ql rp qp uh vh bh bv bu oneE vports u4
      have cm : c∈X := mem_high_list.mpr ⟨all _,ca,ch⟩
      obtain ⟨_,tC⟩ := single_long_fourth_forces_short sat el bm vn all ex big th uv rp qp
        rl ql um vm bM cm cu cv cb oneE vports arm ucap
      subst t
      have only : ∀ t,B u t → LowAt B t → t=r := by
        intro t ut tl
        rcases ucap t ut with rfl|rfl|rfl|rfl
        · exact False.elim (vh tl)
        · rfl
        · exact False.elim (bh tl)
        · exact False.elim (ch tl)
      exact Q.single_long_quartic_singleton_impossible sat el hk hn bm has vn all ex big th rank sum
        ur rq qv uv rl ql uf vf rp qp oneE u4 only
  have listE : doubleEdges G A es=[(e.1,e.2)] := by simpa using de
  rcases dg with ⟨a4,b3⟩|⟨a3,b4⟩
  · exact orient ar rq qb ab rl ql ah bh rp qp (Or.inl listE) (Or.inr ⟨rfl,rfl⟩) a4 b3
  · exact orient (sym qb) (sym rq) (sym ar) (sym ab) ql rl bh ah
      ⟨qp.1.symm,fun i h=>(qp.2 i h).symm⟩ ⟨rp.1.symm,fun i h=>(rp.2 i h).symm⟩
      (Or.inr listE) (Or.inl ⟨rfl,rfl⟩) b4 a3

#print axioms residue_one_long_impossible
end Skeleton

theorem residue_two_excess_strict {k n s : Nat}
    (G : HostSubgraph k n) (sat : saturated G (4*s+2))
    (hk : 3≤k) (hs : 4≤s) (room : 4*s+2≤k*n)
    (es : List (CoreV k n×CoreV k n)) (ex : ExactEdges G es) :
    k*n+s+2≤es.length := by
  have el : 18≤4*s+2 := by omega
  have old := quarter_lower_bound G sat (by omega) hk room es ex
  apply Classical.byContradiction
  intro lt
  have eq : es.length=k*n+s+1 := by omega
  have hn : 0<n := by
    by_cases h : n=0
    · simp [h] at room
    · omega
  let L : List (CoreV k n) := OddHost.verts
  have vn : L.Nodup := EdgeLists.prod_nd (Alternating.enum_nodup _) (Alternating.enum_nodup _)
  have all : ∀ x,x∈L := OddHost.mem_verts
  have lc : L.length=k*n := by simp [L,OddHost.verts,Alternating.enum_length]
  have r : 4*s+2≤L.length := by rwa [lc]
  have budget : es.length=L.length+s+1 := by rwa [lc]
  obtain ⟨A,bm,has,large,five,low,⟨Q⟩⟩ := actual_residue_two_large G sat hs hk hn vn all r ex budget
  have big : 5≤(insideList L A).length := by omega
  obtain ⟨rank,one,hN,sum⟩ := Q.residue_two_only_single_long sat hs hk hn bm has vn all ex big five low budget
  exact Q.residue_one_long_impossible sat el hk hn bm has vn all ex big five (by omega) rank one sum

theorem residue_two_excess_edgeCount {k n s : Nat}
    (G : HostSubgraph k n) (sat : saturated G (4*s+2))
    (hk : 3≤k) (hs : 4≤s) (room : 4*s+2≤k*n) :
    k*n+s+2≤edgeCount G :=
  residue_two_excess_strict G sat hk hs room _ (canonicalEdges_exact G)

theorem strict_even_quarter_edgeCount {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell)
    (hk : 3≤k) (el : 16≤ell) (room : ell≤k*n)
    (even : ∃ q,ell=2*q) : k*n+(ell+3)/4+1≤edgeCount G := by
  obtain ⟨q,hq⟩ := even
  let s := ell/4
  by_cases h : ell%4=0
  · have eq : ell=4*s := by dsimp [s]; omega
    have hs : 4≤s := by omega
    have p := even_excess_edgeCount G (eq ▸ sat) hk hs (eq ▸ room)
    have same : (ell+3)/4=s := by omega
    rwa [same]
  · have eq : ell=4*s+2 := by dsimp [s]; omega
    have hs : 4≤s := by omega
    have p := residue_two_excess_edgeCount G (eq ▸ sat) hk hs (eq ▸ room)
    have same : (ell+3)/4=s+1 := by omega
    rwa [same]

#print axioms residue_two_excess_strict
#print axioms residue_two_excess_edgeCount
#print axioms strict_even_quarter_edgeCount
end LowerPath
end LongCyclePartite


