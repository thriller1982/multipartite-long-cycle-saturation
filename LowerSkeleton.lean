import LowerTrace

namespace LongCyclePartite
namespace LowerPath

section SplitSupport
variable {J K : Type} [DecidableEq K]

theorem splitLast_extra_nodup (key : J → K) {l : List J} (nd : l.Nodup) :
    (splitLast key l).2.Nodup := by
  induction l with
  | nil => simp [splitLast]
  | cons a t ih =>
    obtain ⟨nm,nt⟩ := List.nodup_cons.mp nd
    by_cases h : key a∈(splitLast key t).1.map key
    · have ha : a∉(splitLast key t).2 :=
        fun e => nm ((splitLast_membership key t).mpr (Or.inr e))
      simp [splitLast,h,ha,ih nt]
    · simp [splitLast,h,ih nt]

theorem splitLast_extra_sub (key : J → K) (l : List J) {j : J}
    (m : j∈(splitLast key l).2) : j∈l :=
  (splitLast_membership key l).mpr (Or.inr m)

private theorem list_strip_occurrence {V : Type} {v : V} {l : List V} (m : v∈l) :
    ∃ a b, l=a++v::b := by
  exact List.append_of_mem m

end SplitSupport

abbrev CoreV (k n : Nat) := Vertex k n

noncomputable def standardThreads {k n : Nat} (G : HostSubgraph k n)
    (A : CoreV k n → Prop) (es : List (CoreV k n×CoreV k n)) (S : List (CoreV k n)) :
    List (ThreadKey (CoreV k n)) :=
  threadKeys (edgeNeither (blockLowBit G A) (edgeInsideList es A)) S (doubleEdges G A es)

def endsKey {k n : Nat} (d : ThreadEnds (CoreV k n)) : CoreV k n×CoreV k n := pairKey d.a d.b

theorem endsKey_eq {k n : Nat} {a b : CoreV k n} {d : ThreadEnds (CoreV k n)}
    (e : EdgeEq a b d.pair) : pairKey a b=endsKey d := by
  rcases e with ⟨aa,bb⟩|⟨aa,bb⟩
  · rw [aa,bb]; rfl
  · rw [aa,bb]
    exact key_swaps _ _

theorem endsKey_ends {k n : Nat} (d : ThreadEnds (CoreV k n)) :
    EdgeEq d.a d.b (endsKey d) := key_unordered _ _

theorem degreeAt_key_map {k n : Nat} {J : Type} (get : J → ThreadEnds (CoreV k n))
    (l : List J) (x : CoreV k n) :
    degreeAt (l.map (endsKey ∘ get)) x=degreeAt (l.map (ThreadEnds.pair ∘ get)) x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change hit x (endsKey (get a)).1+hit x (endsKey (get a)).2+
      degreeAt (t.map (endsKey ∘ get)) x = hit x (get a).a+hit x (get a).b+
        degreeAt (t.map (ThreadEnds.pair ∘ get)) x
    rw [ih]
    simp only [endsKey,key_degree_invariant]

private theorem split_map_degree {k n : Nat} {J K : Type} [DecidableEq K]
    (key : J → K) (l : List J) (f : J → CoreV k n×CoreV k n) (x : CoreV k n) :
    degreeAt (l.map f) x =
      degreeAt ((splitLast key l).1.map f) x+degreeAt ((splitLast key l).2.map f) x := by
  unfold degreeAt
  simp only [List.map_map,Function.comp_def]
  exact splitLast_sum key _ l

private theorem sum_app_nat (l r : List Nat) : (l++r).sum=l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih,Nat.add_assoc]

private theorem reverse_degree_map {k n : Nat} {J : Type} (l : List J)
    (f : J → CoreV k n×CoreV k n) (x : CoreV k n) :
    degreeAt (l.reverse.map f) x=degreeAt (l.map f) x := by
  unfold degreeAt
  simp only [List.map_map]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,sum_app_nat,
      List.sum_cons,List.sum_nil,ih,Nat.add_zero,Nat.zero_add,Nat.add_comm]

theorem key_rep_no_reverse {k n : Nat} {J : Type}
    {get : J → ThreadEnds (CoreV k n)} {F : List J}
    (nd : ∀ t∈F, (get t).a≠(get t).b)
    {x y : CoreV k n} (a : (x,y)∈F.map (endsKey ∘ get)) (b : (y,x)∈F.map (endsKey ∘ get)) :
    False := by
  obtain ⟨i,im,hi⟩ := List.mem_map.mp a
  obtain ⟨j,jm,hj⟩ := List.mem_map.mp b
  have e : x≠y := by
    intro eq
    have gg := endsKey_ends (get i)
    rw [show endsKey (get i)=(x,y) from hi] at gg
    rcases gg with ⟨A,B⟩|⟨A,B⟩
    · exact nd i im (A.trans (eq.trans B.symm))
    · exact nd i im (A.trans (eq.symm.trans B.symm))
  have asc (a b : CoreV k n) : a≠b →
      (pairKey a b).1.1.val < (pairKey a b).2.1.val ∨
      ((pairKey a b).1.1.val=(pairKey a b).2.1.val ∧ (pairKey a b).1.2.val<(pairKey a b).2.2.val) := by
    intro neq
    unfold pairKey
    split
    · assumption
    · rename_i h
      simp only
      by_cases t : a.1.val=b.1.val
      · have d : a.2.val≠b.2.val := fun e => neq (Prod.ext (Fin.ext t) (Fin.ext e))
        exact Or.inr ⟨t.symm,by omega⟩
      · exact Or.inl (by omega)
  have ex := asc (get i).a (get i).b (nd i im)
  have ey := asc (get j).a (get j).b (nd j jm)
  change endsKey (get i)=(x,y) at hi
  change endsKey (get j)=(y,x) at hj
  change (endsKey (get i)).1.1.val < (endsKey (get i)).2.1.val ∨
    ((endsKey (get i)).1.1.val = (endsKey (get i)).2.1.val ∧
      (endsKey (get i)).1.2.val < (endsKey (get i)).2.2.val) at ex
  change (endsKey (get j)).1.1.val < (endsKey (get j)).2.1.val ∨
    ((endsKey (get j)).1.1.val = (endsKey (get j)).2.1.val ∧
      (endsKey (get j)).1.2.val < (endsKey (get j)).2.2.val) at ey
  rw [hi] at ex
  rw [hj] at ey
  simp only at ex ey
  rcases ex with ex|⟨e0,e1⟩ <;> rcases ey with ey|⟨e2,e3⟩ <;> omega

structure Skeleton {k n : Nat} (G : HostSubgraph k n) (A : CoreV k n → Prop)
    (vs : List (CoreV k n)) (es : List (CoreV k n×CoreV k n)) where
  single : List (CoreV k n)
  get : ThreadKey (CoreV k n) → ThreadEnds (CoreV k n)
  simple : List (ThreadKey (CoreV k n))
  extra : List (ThreadKey (CoreV k n))
  sound : ∀ t∈standardThreads G A es single, LocalThread (Induced G.adj A) t (get t)
  simpleSub : ∀ t∈simple, t∈standardThreads G A es single
  extraSub : ∀ t∈extra, t∈standardThreads G A es single
  partition : ∀ t∈standardThreads G A es single, t∈simple ∨ t∈extra
  rawCover : ∀ x, ¬ LowAt (Induced G.adj A) x → ∀ y, Induced G.adj A x y →
    ∃ t∈standardThreads G A es single, incidentTo x y (get t)
  simpleNd : (simple.map (endsKey ∘ get)).Nodup
  extraNd : extra.Nodup
  doubleIn : ∀ z w, (z,w)∈doubleEdges G A es → ThreadKey.double (z,w)∈extra
  simpleAdj : ∀ x y, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x y ↔
    (x,y)∈simple.map (endsKey ∘ get) ∨ (y,x)∈simple.map (endsKey ∘ get)
  degreeAdd : ∀ x∈highListOf G A vs, degreeAt (edgeInsideList es A) x =
    degreeAt (simple.map (endsKey ∘ get)) x+degreeAt (extra.map (endsKey ∘ get)) x
  countAdd : (edgeInsideList es A).length+(highListOf G A vs).length =
    simple.length+extra.length+(insideList vs A).length

theorem actual_skeleton {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 5≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (defaultV : CoreV k n) :
    Nonempty (Skeleton G A vs es) := by
  obtain ⟨S,get,ndF,sound,rank,degree,cover⟩ := actual_thread_incidence sat el bm vn all size exactE defaultV
  let F := standardThreads G A es S
  let sig := endsKey ∘ get
  let sep := splitLast sig F.reverse
  have nR : F.reverse.Nodup := List.pairwise_reverse.mpr (ndF.imp Ne.symm)
  have sSub : ∀ t∈sep.1, t∈F := fun t h =>
    List.mem_reverse.mp ((splitLast_membership sig F.reverse).mpr (Or.inl h))
  have eSub : ∀ t∈sep.2, t∈F := fun t h =>
    List.mem_reverse.mp (splitLast_extra_sub sig F.reverse h)
  let B := Induced G.adj A
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  refine ⟨⟨S,get,sep.1,sep.2,sound,sSub,eSub,
    (fun t m => (splitLast_membership sig F.reverse).mp (List.mem_reverse.mpr m)),cover,
    splitLast_keys_nodup sig F.reverse,splitLast_extra_nodup sig nR,?_,?_,?_,?_⟩⟩
  · intro z w hm
    let j := ThreadKey.double (z,w)
    have jm : j∈F := key_double_iff.mpr hm
    obtain ⟨t,tm,di,keyeq⟩ := direct_visible_for_double sound cover jm
    have tq : sig t=sig j := (endsKey_eq keyeq).symm
    let H := edgeNeither (blockLowBit G A) (edgeInsideList es A)
    let D := doubleEdges G A es
    have r : F.reverse = (D.map ThreadKey.double).reverse++
        ((S.map ThreadKey.singleton).reverse++(H.map ThreadKey.direct).reverse) := by
      simp [F,standardThreads,threadKeys,H,D,List.reverse_append]
    have jD : j∈(D.map ThreadKey.double).reverse :=
      List.mem_reverse.mpr (List.mem_map_of_mem _ hm)
    obtain ⟨l,u,i⟩ := list_strip_occurrence jD
    have R : F.reverse=l++j::(u++((S.map ThreadKey.singleton).reverse++(H.map ThreadKey.direct).reverse)) := by
      simp [r,i,List.append_assoc]
    have tH : t∈(H.map ThreadKey.direct).reverse := by
      apply List.mem_reverse.mpr
      rcases di with e|e
      · rw [e] at tm ⊢
        exact List.mem_map_of_mem _ (key_direct_iff.mp tm)
      · rw [e] at tm ⊢
        exact List.mem_map_of_mem _ (key_direct_iff.mp tm)
    have occ : sig j∈(u++((S.map ThreadKey.singleton).reverse++(H.map ThreadKey.direct).reverse)).map sig := by
      rw [←tq]
      apply List.mem_map_of_mem
      exact List.mem_append_right _ (List.mem_append_right _ tH)
    change j∈(splitLast sig F.reverse).2
    rw [R]
    exact splitLast_early_extra sig occ
  · intro x y
    rw [contract_thread_iff @sym sound cover]
    constructor
    · rintro ⟨j,jm,keyeq⟩
      have ex : pairKey x y∈sep.1.map sig := (splitLast_key_membership sig F.reverse).mpr
        (by rw [endsKey_eq keyeq]; exact List.mem_map_of_mem _ (List.mem_reverse.mpr jm))
      unfold pairKey at ex
      split at ex
      · exact Or.inl ex
      · exact Or.inr ex
    · intro same
      have q : ∃ j∈sep.1, EdgeEq x y (endsKey (get j)) := by
        rcases same with mem|mem
        · obtain ⟨j,jm,e⟩ := List.mem_map.mp mem
          exact ⟨j,jm,Or.inl ⟨(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩⟩
        · obtain ⟨j,jm,e⟩ := List.mem_map.mp mem
          exact ⟨j,jm,Or.inr ⟨(congrArg Prod.snd e).symm,(congrArg Prod.fst e).symm⟩⟩
      obtain ⟨j,jm,q⟩ := q
      have h := endsKey_ends (get j)
      rcases q with ⟨x₀,y₀⟩|⟨x₀,y₀⟩ <;> rcases h with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨j,sSub j jm,Or.inl ⟨x₀.trans a.symm,y₀.trans b.symm⟩⟩
      · exact ⟨j,sSub j jm,Or.inr ⟨x₀.trans b.symm,y₀.trans a.symm⟩⟩
      · exact ⟨j,sSub j jm,Or.inr ⟨x₀.trans b.symm,y₀.trans a.symm⟩⟩
      · exact ⟨j,sSub j jm,Or.inl ⟨x₀.trans a.symm,y₀.trans b.symm⟩⟩
  · intro x xm
    have z := split_map_degree sig F.reverse sig x
    rw [reverse_degree_map,degreeAt_key_map] at z
    exact (degree x xm).symm.trans z
  · have eq := splitLast_length sig F.reverse
    rw [List.length_reverse] at eq
    change (edgeInsideList es A).length+(highListOf G A vs).length =
      sep.1.length+sep.2.length+(insideList vs A).length
    change F.length=sep.1.length+sep.2.length at eq
    exact rank.trans (congrArg (fun h => h+(insideList vs A).length) eq)

#print axioms actual_skeleton
end LowerPath
end LongCyclePartite