import LowerResidueTwoDefectTwo
import FlowerCutCounting

namespace LongCyclePartite
namespace LowerPath
open FlowerBase.InsertPath (steps steps_endpoints steps_chain steps_nodup steps_oriented
  steps_no_loop picked picked_iff degree_plus_ends internal_degree_two degree_as_filter_roster)

theorem route_label_step {V : Type} {D : Nat} {tag : V→V→Option (Fin D)}
    {p : List V} {i : Fin D} (m : i∈routeLabels tag p) :
    ∃ a b, (a,b)∈steps p ∧ tag a b=some i := by
  induction p with
  | nil => cases m
  | cons a t ih =>
    cases t with
    | nil => cases m
    | cons b t =>
      cases z : tag a b with
      | none =>
        obtain ⟨x,y,xy,h⟩ := ih (by simpa [routeLabels,z] using m)
        exact ⟨x,y,List.mem_cons_of_mem _ xy,h⟩
      | some j =>
        simp only [routeLabels,z,List.mem_cons] at m
        rcases m with eq|tail
        · subst i
          exact ⟨a,b,List.mem_cons_self _ _,z⟩
        · obtain ⟨x,y,xy,h⟩ := ih tail
          exact ⟨x,y,List.mem_cons_of_mem _ xy,h⟩

theorem labels_cover_at_bound {V : Type} {D : Nat} {tag : V→V→Option (Fin D)}
    {p : List V} (nd : (routeLabels tag p).Nodup)
    (l : D≤(routeLabels tag p).length) (i : Fin D) : i∈routeLabels tag p := by
  classical
  by_cases yes : i∈routeLabels tag p
  · exact yes
  have sub : ∀ {x}, x∈routeLabels tag p → x∈(Alternating.enum D).erase i := by
    intro x xm
    have ne : x≠i := fun h => yes (h ▸ xm)
    exact (List.mem_erase_of_ne ne).mpr (Alternating.enum_mem x)
  have b := sub_length_left_nodup nd @sub
  rw [List.length_erase_of_mem (Alternating.enum_mem i),Alternating.enum_length] at b
  have hi := i.isLt
  omega

theorem path_steps_degree_le_two {V : Type} [BEq V] [LawfulBEq V]
    {p : List V} {x a b : V} (nd : p.Nodup) (h : p.head?=some a)
    (t : p.getLast?=some b) : degreeAt (steps p) x≤2 := by
  classical
  have eq := degree_plus_ends (x:=x) h t
  by_cases m : x∈p
  · rw [sum_hit_present nd m] at eq
    omega
  · rw [sum_hit_absent m] at eq
    omega

theorem path_picked_symmetric {V : Type} [BEq V] [LawfulBEq V]
    {p : List V} {x y : V} (h : picked p x y=true) : picked p y x=true :=
  picked_iff.mpr (picked_iff.mp h).symm

theorem path_picked_adjacency {V : Type} [BEq V] [LawfulBEq V]
    {R : V→V→Prop} {p : List V} {x y : V}
    (sym : ∀ {u v}, R u v → R v u) (c : chain R p)
    (m : picked p x y=true) : R x y :=
  (picked_iff.mp m).elim (steps_chain c) (fun e => sym (steps_chain c e))

theorem internal_low_uses_both {V : Type} [BEq V] [LawfulBEq V]
    {R : V→V→Prop} {p : List V} {a b x y z : V}
    (sym : ∀ {u v}, R u v → R v u) (nd : p.Nodup) (c : chain R p)
    (h : p.head?=some a) (t : p.getLast?=some b)
    (xA : x≠a) (xB : x≠b) (xm : x∈p) (nb : NeighborPair R x y z) :
    picked p x y=true ∧ picked p x z=true := by
  have eq := internal_degree_two nd h t xm xA xB
  have m := degree_as_filter_roster nd (N:=[y,z]) (by simp [nb.1])
    (fun v pck => by
      have r := nb.2 v (path_picked_adjacency @sym c pck)
      simpa using r)
  rw [eq] at m
  cases q : picked p x y <;> cases q' : picked p x z <;> simp [q,q'] at m ⊢

namespace Skeleton
variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

theorem path_uses_incident_double (Q : Skeleton G A vs es) {e : CoreV k n×CoreV k n}
    (em : e∈doubleEdges G A es) {p : List (CoreV k n)} {a b : CoreV k n}
    (nd : p.Nodup) (ch : chain (Induced G.adj A) p)
    (hd : p.head?=some a) (tl : p.getLast?=some b)
    (ah : ¬LowAt (Induced G.adj A) a) (bh : ¬LowAt (Induced G.adj A) b)
    (allD : (doubleEdges G A es).length≤(routeLabels (doubleTag (doubleEdges G A es)) p).length)
    {x : CoreV k n} (xm : x=(Q.get (.double e)).a ∨ x=(Q.get (.double e)).b) :
    ∃ y, incidentTo x y (Q.get (.double e)) ∧ picked p x y=true := by
  let B := Induced G.adj A
  let D := doubleEdges G A es
  have sym : ∀ {u v}, B u v → B v u := fun g => ⟨G.symmetric g.1,g.2.2,g.2.1⟩
  obtain ⟨i,ie⟩ := index_of_mem em
  obtain ⟨u,v,uv,ij⟩ := route_label_step
    (labels_cover_at_bound (labels_nodup doubleTag_unique_pair nd) allD i)
  have tag := doubleTag_some ij
  rw [ie] at tag
  have rp := steps_endpoints uv
  have ems : e.1∈p ∧ e.2∈p := by
    rcases tag with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨l ▸ rp.1,r ▸ rp.2⟩
    · exact ⟨r ▸ rp.2,l ▸ rp.1⟩
  have dj := Q.sound _ (Q.extraSub _ (Q.doubleIn e.1 e.2 em))
  have step_aux {j f} (good : LocalThread B j f)
      (dj : j=.double e) (xm : x=f.a ∨ x=f.b) :
      ∃ y, incidentTo x y f ∧ picked p x y=true := by
    cases good with
    | direct => cases dj
    | singleton => cases dj
    | @double v w z t _ _ _ _ zl tlow _ _ pairZ pairT _ =>
      have equal := ThreadKey.double.inj dj
      have ez : z=e.1 := congrArg Prod.fst equal
      have et : t=e.2 := congrArg Prod.snd equal
      have zIn : z∈p := ez.symm ▸ ems.1
      have tIn : t∈p := et.symm ▸ ems.2
      rcases xm with rfl|rfl
      · have distinctA : z≠a := fun eq => ah (eq ▸ zl)
        have distinctB : z≠b := fun eq => bh (eq ▸ zl)
        have pz := internal_low_uses_both @sym nd ch hd tl distinctA distinctB zIn pairZ
        exact ⟨z,Or.inl ⟨rfl,rfl⟩,path_picked_symmetric pz.1⟩
      · have distinctA : t≠a := fun eq => ah (eq ▸ tlow)
        have distinctB : t≠b := fun eq => bh (eq ▸ tlow)
        have pt := internal_low_uses_both @sym nd ch hd tl distinctA distinctB tIn pairT
        exact ⟨t,Or.inr ⟨rfl,rfl⟩,path_picked_symmetric pt.2⟩
  exact step_aux dj rfl xm

theorem path_double_occurrence_bound (Q : Skeleton G A vs es)
    {ell : Nat} (sat : saturated G ell) (el : 5≤ell)
    (bm : MaximalRobust G.adj A) (vn : vs.Nodup) (size : 5≤(insideList vs A).length)
    (ex : ExactEdges G es) {p : List (CoreV k n)} {a b x : CoreV k n}
    (nd : p.Nodup) (ch : chain (Induced G.adj A) p)
    (hd : p.head?=some a) (tl : p.getLast?=some b)
    (ah : ¬LowAt (Induced G.adj A) a) (bh : ¬LowAt (Induced G.adj A) b)
    (al : (doubleEdges G A es).length≤(routeLabels (doubleTag (doubleEdges G A es)) p).length)
    (incident : ∀ e∈doubleEdges G A es,x=(Q.get (.double e)).a ∨ x=(Q.get (.double e)).b) :
    (doubleEdges G A es).length≤2 := by
  classical
  let B := Induced G.adj A
  let D := doubleEdges G A es
  have sym : ∀ {u v}, B u v → B v u := fun g => ⟨G.symmetric g.1,g.2.2,g.2.1⟩
  have src : ∀ e∈D,∃ y, incidentTo x y (Q.get (.double e)) ∧ picked p x y=true :=
    fun e em => Q.path_uses_incident_double em nd ch hd tl ah bh al (incident e em)
  let near (e : CoreV k n×CoreV k n) : CoreV k n :=
    if h : e∈D then Classical.choose (src e h) else x
  have selected (e : CoreV k n×CoreV k n) (em : e∈D) :
      incidentTo x (near e) (Q.get (.double e)) ∧ picked p x (near e)=true := by
    simp only [near,dif_pos em]
    exact Classical.choose_spec (src e em)
  have ndD : D.Nodup := (edge_inside_nd ex.1 A).filter _
  have ndN : (D.map near).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ndD
    intro e f em fm ne same
    have eL := Q.extraSub _ (Q.doubleIn e.1 e.2 em)
    have fL := Q.extraSub _ (Q.doubleIn f.1 f.2 fm)
    have ee := incident_origin @sym (Q.sound _ eL) (selected e em).1
    have ff := incident_origin @sym (Q.sound _ fL) (same.symm ▸ (selected f fm).1)
    apply ne
    apply ThreadKey.double.inj
    apply origins_unique ee ff
    · intro j h jd hd
      cases jd
    · intro j h jd hd
      have q := ThreadKey.double.inj jd
      have r := ThreadKey.double.inj hd
      change e=j at q
      change f=h at r
      intro eq
      have m1 : j∈es := (double_mem.mp (q ▸ em)).1
      have m2 : h∈es := (double_mem.mp (r ▸ fm)).1
      exact ex.2.1 _ _ m1 (by have h := congrArg Prod.swap eq; simp only [Prod.swap_prod_mk] at h; rw [h]; exact m2)
    · intro z w ly lz lw yz yw
      apply Classical.byContradiction
      intro h
      exact actual_block_no_three_lows sat el bm (inside_nd vn A)
        (fun _ m => (inside_mem.mp m).2) size (sym yz) yw h lz ly lw
  have sub : ∀ {y},y∈D.map near → y∈neighborsIn (steps p) x := by
    intro y ym
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp ym
    exact mem_neighborsIn.mpr (picked_iff.mp (selected e em).2)
  have monot := sub_length_left_nodup ndN @sub
  rw [List.length_map,←degree_eq_neighborsIn (steps_no_loop nd)] at monot
  exact Nat.le_trans monot (path_steps_degree_le_two nd hd tl)

theorem no_defect_one_three_long (Q : Skeleton G A vs es) {s : Nat}
    (sat : saturated G (4*s+2)) (hs : 4≤s) (bm : MaximalRobust G.adj A)
    (vn : vs.Nodup) (all : ∀ x,x∈vs) (size : 5≤(insideList vs A).length)
    (ex : ExactEdges G es)
    (oldN : (highListOf G A vs).length=2*s)
    (sum : ((highListOf G A vs).map (fun x => Q.jointDegree x-3)).sum=2)
    (three : (doubleEdges G A es).length=3)
    (assign : CoreV k n×CoreV k n → CoreV k n)
    (into : ∀ e∈doubleEdges G A es, assign e∈highListOf G A vs)
    (touch : ∀ e∈doubleEdges G A es,assign e=(Q.get (.double e)).a ∨ assign e=(Q.get (.double e)).b)
    (profile : ∀ x∈highListOf G A vs,
      (countCharges (doubleEdges G A es) assign x=0 ∧ Q.jointDegree x=3) ∨
      (countCharges (doubleEdges G A es) assign x=3 ∧
        degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=3)) : False := by
  classical
  let X := highListOf G A vs
  let D := doubleEdges G A es
  let g := fun x => Q.jointDegree x-3
  let B := Induced G.adj A
  change X.length=2*s at oldN
  change (X.map g).sum=2 at sum
  change D.length=3 at three
  have nd : X.Nodup := (inside_nd vn A).filter _
  have min : ∀ x∈X,3≤Q.jointDegree x := by
    intro x xm
    have q := Q.degreeAdd x xm
    change degreeAt (edgeInsideList es A) x=Q.jointDegree x at q
    rw [←q]
    exact Skeleton.high_min_three bm vn size ex x xm
  obtain ⟨e,em⟩ : ∃ e,e∈D := by
    cases z : D with
    | nil => rw [z] at three; simp at three
    | cons a t => exact ⟨a,by simp [z]⟩
  obtain ⟨a,am,b,bm0,diff,_⟩ := Q.actual_double_old_pair all em
  have exists_colored : ∃ x∈X,∃ y∈X,x.1≠y.1 ∧ ¬G.adj x y := by
    apply Classical.byContradiction
    intro no
    have complete : ∀ x∈X, ∀ y∈X,x.1≠y.1 → G.adj x y := by
      intro x xm y ym ne
      exact Classical.byContradiction (fun miss => no ⟨x,xm,y,ym,ne,miss⟩)
    obtain ⟨α,αm,cubic⟩ := Q.exists_cubic_old_of_excess min (by
      change (X.map g).sum<X.length
      rw [sum,oldN]
      omega)
    have other : ∃ y∈X,y.1≠α.1 := by
      by_cases h : a.1=α.1
      · exact ⟨b,bm0,fun hb => diff (h.trans hb.symm)⟩
      · exact ⟨a,am,h⟩
    obtain ⟨J,K,jdef,kdef,k1,k3,parts,kdegree,kcost⟩ :=
      Q.cross_color_partition vn complete αm cubic other
    change J.length+K.length=X.length at parts
    change K.length*(J.length-3)≤(X.map g).sum at kcost
    rw [sum] at kcost
    have kc : K.length*(X.length-K.length-3)≤2 := by
      have eq : X.length-K.length=J.length := by omega
      rwa [eq]
    have impossible := ResidueTwo.separate_classes (t:=2) (by omega : 8≤X.length)
      (by decide) ⟨k1,k3⟩ kc
    omega
  obtain ⟨x,xm,y,ym,ne,miss⟩ := exists_colored
  let high := fun z => decide (A z) && blockHigh B z
  have selects : ∀ z∈X, high z=true := by
    intro z zm
    obtain ⟨_,hA,hH⟩ := mem_high_list.mp zm
    simp [high,hA,blockHigh_iff,hH]
  have cover : ∀ z, high z → z∈X := by
    intro z h
    have m : A z ∧ ¬LowAt B z := by simpa [high,blockHigh_iff] using h
    exact mem_high_list.mpr ⟨all z,m.1,m.2⟩
  have tagging : ∀ {a b}, B a b → 1 ≤ highBit high a+highBit high b+labelBit (doubleTag D) a b := by
    intro a b e
    simpa [highBit,high,D,e.2.1,e.2.2] using doubleTag_cover_edge ex e
  have p := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ ne miss)
  have q := maximal_robust_captures G.symmetric bm (mem_high_list.mp xm).2.1 (mem_high_list.mp ym).2.1 p
  obtain ⟨p,pn,pc,ph,pt,lo,freeze,nr,dr⟩ :=
    path_budget_both_old doubleTag_unique_pair @tagging nd cover (selects x xm) (selects y ym) q
  change p.length+1≤2*(p.filter high).length+(routeLabels (doubleTag D) p).length at freeze
  have allD : D.length≤(routeLabels (doubleTag D) p).length := by omega
  let z := assign e
  have zIn : z∈X := into e em
  have positive (j : CoreV k n×CoreV k n) (jm : j∈D) :
      countCharges D assign (assign j)≠0 := by
    rw [countCharges_filter]
    intro nil
    have m : j∈D.filter (fun b => assign j==assign b) := List.mem_filter.mpr ⟨jm,by simp⟩
    cases h : D.filter (fun b => assign j==assign b) with
    | nil => rw [h] at m; cases m
    | cons a t => simp [h] at nil
  have z3 : countCharges D assign z=3 := ((profile z zIn).resolve_left (fun h => positive e em h.1)).1
  have total := charges_sum nd into
  change (X.map (countCharges D assign)).sum=D.length at total
  have same (j : CoreV k n×CoreV k n) (jm : j∈D) : assign j=z := by
    by_cases diff : assign j=z
    · exact diff
    · have j3 : countCharges D assign (assign j)=3 :=
        ((profile (assign j) (into j jm)).resolve_left (fun h => positive j jm h.1)).1
      have costs := sum_two_cost nd (countCharges D assign) (into j jm) zIn diff
      rw [j3,z3,total,three] at costs
      omega
  have incident : ∀ j∈D,z=(Q.get (.double j)).a ∨ z=(Q.get (.double j)).b :=
    fun j jm => same j jm ▸ touch j jm
  have small := Q.path_double_occurrence_bound sat (by omega) bm vn size ex pn pc ph pt
    (mem_high_list.mp xm).2.2 (mem_high_list.mp ym).2.2 allD incident
  change D.length≤2 at small
  omega

#print axioms no_defect_one_three_long
#print axioms route_label_step
#print axioms labels_cover_at_bound
#print axioms path_uses_incident_double
#print axioms path_double_occurrence_bound
end Skeleton
end LowerPath
end LongCyclePartite
