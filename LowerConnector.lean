import LowerOverlap

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem split_cut_failure {u v : V} (p : List V) (cp : chain R p)
    (bad : ¬chain (CutEdge R u v) p) :
    (∃ l r, p=l++u::v::r) ∨ ∃ l r, p=l++v::u::r := by
  induction p with
  | nil => exact False.elim (bad trivial)
  | cons a r ih =>
    cases r with
    | nil => exact False.elim (bad trivial)
    | cons b r =>
      classical
      by_cases edge : CutEdge R u v a b
      · rcases ih cp.2 (fun hc => bad ⟨edge,hc⟩) with ⟨l,r,h⟩|⟨l,r,h⟩
        · exact Or.inl ⟨a::l,r,congrArg (List.cons a) h⟩
        · exact Or.inr ⟨a::l,r,congrArg (List.cons a) h⟩
      · by_cases s : a=u ∧ b=v
        · obtain ⟨rfl,rfl⟩ := s
          exact Or.inl ⟨[],r,rfl⟩
        · by_cases t : a=v ∧ b=u
          · obtain ⟨rfl,rfl⟩ := t
            exact Or.inr ⟨[],r,rfl⟩
          · exact False.elim (edge ⟨cp.1,s,t⟩)

theorem forced_bridge_order {u v a b : V} (bridge : Bridge R u v)
    (pre : WalkOn (CutEdge R u v) (fun _ => True) u a)
    (post : WalkOn (CutEdge R u v) (fun _ => True) b v)
    {p : List V} (nd : p.Nodup) (cp : chain R p) (hs : p.head? = some a)
    (he : p.getLast? = some b) :
    ∃ l r, p=l++u::v::r := by
  have bad : ¬chain (CutEdge R u v) p := fun h =>
    bridge.2 (walk_trans (walk_trans pre ⟨p,h,hs,he,fun _ _ => trivial⟩) post)
  rcases split_cut_failure p cp bad with h|⟨l,r,rfl⟩
  · exact h
  · let Q := l++[v]
    have form : l++v::u::r = Q++(u::r) := by simp [Q,List.append_assoc]
    have qn : u∉Q := by
      have nd' : (Q++(u::r)).Nodup := form ▸ nd
      intro m
      exact (List.pairwise_append.mp nd').2.2 u m u (by simp) rfl
    have cq : chain R Q := chain_left _ _ (form ▸ cp)
    have hq : Q.head? = some a := by
      cases l with
      | nil => exact hs
      | cons x r => exact hs
    have eq : Q.getLast? = some v := by
      change (l++[v]).getLast? = some v
      rw [List.getLast?_append]; rfl
    exact False.elim (bridge.2 (walk_trans pre
      ⟨Q,chain_avoids_edge _ cq qn,hq,eq,fun _ _ => trivial⟩))

theorem connector_route_bound [BEq V] [LawfulBEq V] {A B : V → Prop}
    (sym : ∀ {i j}, R i j → R j i) (maxA : MaximalRobust R A) (maxB : MaximalRobust R B)
    {xs ys : List V} (xn : xs.Nodup) (yn : ys.Nodup)
    (ax : ∀ u, A u → u∈xs) (by' : ∀ u, B u → u∈ys)
    {s t a b : V} (sa : A s) (aa : A a) (tb : B t) (bb : B b)
    {p l m r : List V} (eq : p=(l++[a])++m++b::r)
    (nd : p.Nodup) (cp : chain R p) (hs : p.head? = some s)
    (he : p.getLast? = some t) : p.length ≤ xs.length+m.length+ys.length := by
  let L := l++[a]
  let T := b::r
  have eg : p=L++(m++T) := by simpa [L,T,List.append_assoc] using eq
  have cl := chain_left L (m++T) (eg ▸ cp)
  have et : p=(L++m)++T := eq
  have ct := chain_right (L++m) T (et ▸ cp)
  have nl := (List.pairwise_append.mp (eg ▸ nd)).1
  have nt := (List.pairwise_append.mp (et ▸ nd)).2.1
  have lStart : L.head? = some s := by cases l <;> simpa [eq,L] using hs
  have lEnd : L.getLast? = some a := by
    change (l++[a]).getLast? = some a
    rw [List.getLast?_append]; rfl
  have tEnd : T.getLast? = some t := by
    have h := he
    rw [et,List.getLast?_append] at h
    cases tz : T.getLast? with
    | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp tz))
    | some z => simpa [tz] using h
  have il := maximal_robust_contains_path sym maxA nl cl lStart lEnd sa aa
  have ir := maximal_robust_contains_path sym maxB nt ct rfl tEnd bb tb
  have m1 := EdgeLists.subLength nl xn (fun {x} hm => ax x (il x hm))
  have m2 := EdgeLists.subLength nt yn (fun {x} hm => by' x (ir x hm))
  have plen : p.length = L.length+m.length+T.length := by
    rw [eg]
    simp only [List.length_append]
    omega
  rw [plen]
  omega

theorem one_bridge_route_bound [BEq V] [LawfulBEq V] {A B : V → Prop}
    (sym : ∀ {i j}, R i j → R j i) (maxA : MaximalRobust R A) (maxB : MaximalRobust R B)
    {xs ys : List V} (xn : xs.Nodup) (yn : ys.Nodup)
    (ax : ∀ u, A u → u∈xs) (by' : ∀ u, B u → u∈ys)
    {s t a b : V} (sa : A s) (aa : A a) (tb : B t) (bb : B b)
    (ba : ¬A b) (ab : ¬B a) (bridge : Bridge R a b)
    {ell : Nat} (path : longPath R ell s t) : ell≤xs.length+ys.length := by
  have A1 : WalkOn (CutEdge R a b) (fun _ => True) a s :=
    walk_avoid_cut_right (walk_mono
      (maxA.1 b a s aa sa (fun e => ba (e ▸ aa)) (fun e => ba (e ▸ sa))) (fun _ h => h.2))
  have B1 : WalkOn (CutEdge R a b) (fun _ => True) t b :=
    walk_avoid_cut_left (walk_mono
      (maxB.1 a t b tb bb (fun e => ab (e ▸ tb)) (fun e => ab (e ▸ bb))) (fun _ h => h.2))
  obtain ⟨p,nd,ch,hs,he,len⟩ := path
  obtain ⟨l,r,eq⟩ := forced_bridge_order bridge A1 B1 nd ch hs he
  have eq2 : p=(l++[a])++[]++b::r := by simp [eq,List.append_assoc]
  have bd := connector_route_bound sym maxA maxB xn yn ax by' sa aa tb bb eq2 nd ch hs he
  simp at bd
  omega

theorem two_bridge_route_bound [BEq V] [LawfulBEq V] {A B : V → Prop}
    (sym : ∀ {i j}, R i j → R j i) (maxA : MaximalRobust R A) (maxB : MaximalRobust R B)
    {xs ys : List V} (xn : xs.Nodup) (yn : ys.Nodup)
    (ax : ∀ u, A u → u∈xs) (by' : ∀ u, B u → u∈ys)
    {s t a b c : V} (sa : A s) (aa : A a) (tb : B t) (bb : B b)
    (ab : ¬B a) (ca : ¬A c) (cb : ¬B c)
    (e1 : Bridge R a c) (e2 : Bridge R c b)
    {ell : Nat} (path : longPath R ell s t) : ell≤xs.length+ys.length+1 := by
  have A1 : WalkOn (CutEdge R a c) (fun _ => True) a s :=
    walk_avoid_cut_right (walk_mono
      (maxA.1 c a s aa sa (fun e => ca (e ▸ aa)) (fun e => ca (e ▸ sa))) (fun _ h => h.2))
  have B1 : WalkOn (CutEdge R a c) (fun _ => True) t b :=
    walk_avoid_cut_left (walk_mono
      (maxB.1 a t b tb bb (fun e => ab (e ▸ tb)) (fun e => ab (e ▸ bb))) (fun _ h => h.2))
  have BC : WalkOn (CutEdge R a c) (fun _ => True) b c := by
    apply walk_avoid_cut_left
    refine ⟨[b,c],⟨sym e2.1,trivial⟩,rfl,rfl,?_⟩
    intro x h
    simp at h
    rcases h with rfl|rfl
    · exact fun e => ab (e ▸ bb)
    · exact fun e => ca (e.symm ▸ aa)
  obtain ⟨p,nd,ch,hs,he,len⟩ := path
  obtain ⟨l,r,eq⟩ := forced_bridge_order e1 A1 (walk_trans B1 BC) nd ch hs he
  have eq1 : p=(l++[a])++c::r := by simp [eq,List.append_assoc]
  have cq := chain_right (l++[a]) (c::r) (eq1 ▸ ch)
  have nq := (List.pairwise_append.mp (eq1 ▸ nd)).2.1
  have he1 : (c::r).getLast? = some t := by
    have e := he
    rw [eq1,List.getLast?_append] at e
    cases h : (c::r).getLast? with
    | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp h))
    | some z => simpa [h] using e
  have B2 : WalkOn (CutEdge R c b) (fun _ => True) t b :=
    walk_avoid_cut_left (walk_mono
      (maxB.1 c t b tb bb (fun e => cb (e ▸ tb)) (fun e => cb (e ▸ bb))) (fun _ h => h.2))
  obtain ⟨pre,endP,cut⟩ := forced_bridge_order (a:=c) e2 (walk_refl trivial) B2 nq cq rfl he1
  have n' : (pre++c::b::endP).Nodup := cut ▸ nq
  have h' : (pre++c::b::endP).head? = some c := cut ▸ (rfl : (c::r).head? = some c)
  have pre0 := prepend_start_unique n' h'
  have eq2 : p=(l++[a])++[c]++b::endP := by
    rw [eq1,cut,pre0]
    simp [List.append_assoc]
  have bd := connector_route_bound sym maxA maxB xn yn ax by' sa aa tb bb eq2 nd ch hs he
  simp at bd
  omega

#print axioms two_bridge_route_bound

#print axioms forced_bridge_order
#print axioms one_bridge_route_bound
end LowerPath
end LongCyclePartite