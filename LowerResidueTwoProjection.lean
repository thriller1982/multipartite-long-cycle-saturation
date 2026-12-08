import LowerResidueTwoWeighted
import FlowerGapMarked

namespace LongCyclePartite
namespace LowerPath

private theorem prepend_keeps_last {V : Type} {x y : V} {L : List V}
    (h : L.getLast?=some y) : (x::L).getLast?=some y := by
  cases L with
  | nil => cases h
  | cons a t => exact h

theorem high_projection {V : Type} {R : V→V→Prop} (hi : V→Bool)
    (no3 : ∀ {a b c}, a≠c → R a b → R b c → hi a=false → hi b=false → hi c=false → False)
    {x y : V} (p : List V) (nd : p.Nodup) (ch : chain R p)
    (h : p.head?=some x) (t : p.getLast?=some y) (hx : hi x=true) (hy : hi y=true) :
    chain (Contract R (fun a => hi a=false)) (p.filter hi) ∧
      (p.filter hi).head?=some x ∧ (p.filter hi).getLast?=some y := by
  cases p with
  | nil => cases h
  | cons a q =>
    have aX : a=x := Option.some.inj h
    subst a
    obtain ⟨noX,qnd⟩ := List.nodup_cons.mp nd
    cases q with
    | nil =>
      have xy : x=y := Option.some.inj t
      subst y
      simp [hx,chain]
    | cons b q =>
      have t' : (b::q).getLast?=some y := by simpa using t
      have xb : x≠b := fun e => noX (by simp [e])
      by_cases hb0 : hi b=false
      · have hb := hb0
        cases q with
        | nil => have e : b=y := Option.some.inj t'; subst b; simp [hy] at hb
        | cons c q =>
          obtain ⟨notB,ndC⟩ := List.nodup_cons.mp qnd
          have t'' : (c::q).getLast?=some y := by simpa using t'
          have xc : x≠c := fun e => noX (by simp [e])
          by_cases hc0 : hi c=false
          · have hc := hc0
            cases q with
            | nil => have e : c=y := Option.some.inj t''; subst c; simp [hy] at hc
            | cons d q =>
              have bD : b≠d := fun e => notB (by simp [e])
              have xD : x≠d := fun e => noX (by simp [e])
              have hd : hi d=true := by
                cases hD : hi d
                · exact False.elim (no3 bD ch.2.1 ch.2.2.1 hb hc hD)
                · rfl
              have part := high_projection hi @no3 (d::q) (List.nodup_cons.mp ndC).2
                ch.2.2.2 rfl (by simpa using t'') hd hy
              have xd' : Contract R (fun a => hi a=false) x d :=
                ⟨by simp [hx],by simp [hd],xD,Or.inr (Or.inr ⟨b,c,hb,hc,ch.1,ch.2.1,ch.2.2.1⟩)⟩
              have join := chain_prepend part.1 part.2.1 xd'
              rw [List.filter_cons,if_pos hx,List.filter_cons,if_neg (by simp [hb]),List.filter_cons,if_neg (by simp [hc])]
              exact ⟨join,by simp,prepend_keeps_last part.2.2⟩
          · have hc : hi c=true := by cases z : hi c <;> simp [z] at hc0 ⊢
            have part := high_projection hi @no3 (c::q) ndC ch.2.2 rfl t'' hc hy
            have xc' : Contract R (fun a => hi a=false) x c :=
              ⟨by simp [hx],by simp [hc],xc,Or.inr (Or.inl ⟨b,hb,ch.1,ch.2.1⟩)⟩
            have join := chain_prepend part.1 part.2.1 xc'
            rw [List.filter_cons,if_pos hx,List.filter_cons,if_neg (by simp [hb])]
            exact ⟨join,by simp,prepend_keeps_last part.2.2⟩
      · have hb : hi b=true := by cases z : hi b <;> simp [z] at hb0 ⊢
        have part := high_projection hi @no3 (b::q) qnd ch.2 rfl t' hb hy
        have xb' : Contract R (fun a => hi a=false) x b :=
          ⟨by simp [hx],by simp [hb],xb,Or.inl ch.1⟩
        have join := chain_prepend part.1 part.2.1 xb'
        rw [List.filter_cons,if_pos hx]
        exact ⟨join,by simp,prepend_keeps_last part.2.2⟩
termination_by p.length

open FlowerBase.InsertPath (steps steps_chain steps_nodup picked picked_iff)

theorem count_direct_as_steps {V : Type} (high : V→Bool) (p : List V) :
    countDirect high p=((steps p).filter (fun e => high e.1 && high e.2)).length := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t =>
      simp only [countDirect,steps,List.filter_cons]
      cases h : high x <;> cases g : high y <;> simp [h,g,←ih,Nat.add_comm]

theorem two_direct_steps_cost {V : Type} [BEq V] [LawfulBEq V]
    {hi : V→Bool} {p : List V} (np : p.Nodup)
    {x y u v : V} (e : picked p x y=true) (f : picked p u v=true)
    (ne : ¬((x=u ∧ y=v) ∨ (x=v ∧ y=u)))
    (hx : hi x=true) (hy : hi y=true) (hu : hi u=true) (hv : hi v=true) :
    2≤countDirect hi p := by
  rw [count_direct_as_steps]
  let L := (steps p).filter (fun e => hi e.1 && hi e.2)
  have n : L.Nodup := (steps_nodup np).filter _
  have pair {a b : V} (m : (a,b)∈steps p) (i : hi a=true) (j : hi b=true) : (a,b)∈L :=
    List.mem_filter.mpr ⟨m,by simp [i,j]⟩
  have sep {a b c d : V} (g : (a,b)=(c,d)) : a=c ∧ b=d :=
    ⟨congrArg Prod.fst g,congrArg Prod.snd g⟩
  rcases picked_iff.mp e with z|z <;> rcases picked_iff.mp f with w|w
  · exact two_members_length n (pair z hx hy) (pair w hu hv) (fun g => ne (Or.inl (sep g)))
  · exact two_members_length n (pair z hx hy) (pair w hv hu) (fun g => ne (Or.inr (sep g)))
  · exact two_members_length n (pair z hy hx) (pair w hu hv) (fun g => ne (Or.inr ⟨(sep g).2,(sep g).1⟩))
  · exact two_members_length n (pair z hy hx) (pair w hv hu) (fun g => ne (Or.inl ⟨(sep g).2,(sep g).1⟩))

theorem actual_project_old_ends {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 5≤ell)
    {A : CoreV k n→Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    (size : 5≤(insideList vs A).length)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es)
    (tight : 2*(highListOf G A vs).length+(doubleEdges G A es).length≤ell+2)
    {x y : CoreV k n} (xm : x∈highListOf G A vs) (ym : y∈highListOf G A vs)
    (diff : x.1≠y.1) (miss : ¬G.adj x y) :
    ∃ p : List (CoreV k n), p.Nodup ∧ chain (Induced G.adj A) p ∧
      p.head?=some x ∧ p.getLast?=some y ∧ ell≤p.length ∧
      countDirect (coreHigh G A) p+ell+1≤
        2*(highListOf G A vs).length+(doubleEdges G A es).length ∧
      (∀ z∈highListOf G A vs,z∈p.filter (coreHigh G A)) ∧
      chain (Contract (fun a b => picked p a b=true ∧ Induced G.adj A a b)
        (fun z => coreHigh G A z=false)) (p.filter (coreHigh G A)) ∧
      (p.filter (coreHigh G A)).head?=some x ∧ (p.filter (coreHigh G A)).getLast?=some y := by
  classical
  let D := doubleEdges G A es
  let X := highListOf G A vs
  let B := Induced G.adj A
  let h := coreHigh G A
  have xn : X.Nodup := (inside_nd vn _).filter _
  have choose : ∀ z∈X,h z=true := fun _ m =>
    coreHigh_iff.mpr (mem_high_list.mp m).2
  have cover : ∀ z, h z=true → z∈X := fun z zc =>
    mem_high_list.mpr ⟨all z,(coreHigh_iff.mp zc).1,(coreHigh_iff.mp zc).2⟩
  have loc : ∀ {a b}, B a b → 1≤ highBit h a + highBit h b + labelBit (doubleTag D) a b := by
    intro a b e
    simpa [h,coreHigh,blockHigh,highBit,e.2.1,e.2.2,B,D] using doubleTag_cover_edge ex e
  have raw := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff miss)
  obtain ⟨p,pn,pc,ph,pt,pl⟩ := maximal_robust_captures G.symmetric bm
    (mem_high_list.mp xm).2.1 (mem_high_list.mp ym).2.1 raw
  have pickedC : chain (fun a b => picked p a b=true ∧ B a b) p := by
    apply FlowerBase.chain_from_steps p
    intro a ha
    rcases a with ⟨u,v⟩
    exact ⟨picked_iff.mpr (Or.inl ha),steps_chain pc ha⟩
  have projecting := high_projection h
    (fun {a b c} ne ab bc al bl cl => actual_block_no_three_lows sat el bm (inside_nd vn _)
      (fun _ m => (inside_mem.mp m).2) size ab.2 bc.2 ne
      ((coreLow_iff ab.2.2.1).mp al) ((coreLow_iff ab.2.2.2).mp bl)
      ((coreLow_iff bc.2.2.2).mp cl)) p pn pickedC ph pt (choose x xm) (choose y ym)
  refine ⟨p,pn,pc,ph,pt,pl,?_,?_,projecting.1,projecting.2⟩
  all_goals
    cases p with
    | nil => cases ph
    | cons a q =>
      have ax := Option.some.inj ph
      subst a
      have weighted := weighted_route_balance @loc pc pt
      have xb : highBit h x=1 := by simp [highBit,choose x xm]
      have yb : highBit h y=1 := by simp [highBit,choose y ym]
      rw [xb,yb] at weighted
      have m := EdgeLists.subLength (pn.filter h) xn
        (fun {z} zc => cover z (List.mem_filter.mp zc).2)
      have d := EdgeLists.subLength (labels_nodup doubleTag_unique_pair pn) (Alternating.enum_nodup D.length)
        (fun {z} _ => Alternating.enum_mem z)
      simp only [Alternating.enum_length] at d
      change (routeLabels (doubleTag D) (x::q)).length≤D.length at d
      change 2*X.length+D.length≤ell+2 at tight
      first
      | change countDirect h (x::q)+ell+1≤2*X.length+D.length
        omega
      | have eq : ((x::q).filter h).length=X.length := by omega
        intro z zm
        apply Classical.byContradiction
        intro no
        have sub : ∀ {a},a∈(x::q).filter h → a∈X.erase z := by
          intro a aM
          have ne : a≠z := fun e => no (e ▸ aM)
          exact (List.mem_erase_of_ne ne).mpr (cover a (List.mem_filter.mp aM).2)
        have b := sub_length_left_nodup (pn.filter h) @sub
        change ((x::q).filter h).length≤(X.erase z).length at b
        rw [List.length_erase_of_mem (show z∈X from zm)] at b
        have nz : 0<X.length := List.length_pos_of_mem zm
        omega
#print axioms high_projection
#print axioms two_direct_steps_cost
#print axioms actual_project_old_ends
end LowerPath
end LongCyclePartite
