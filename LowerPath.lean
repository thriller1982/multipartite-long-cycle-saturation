import PathKit

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem mem_first {p : List V} {x : V} (h : p.head? = some x) : x ∈ p := by
  cases p with
  | nil => cases h
  | cons y q => simp at h; simp [h]

theorem chain_left : ∀ (p q : List V), chain R (p++q) → chain R p
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | x::y::p,q,h => ⟨h.1,chain_left (y::p) q h.2⟩

theorem chain_right : ∀ (p q : List V), chain R (p++q) → chain R q
  | [], _, h => h
  | x::p, q, h => by
    cases t : p++q with
    | nil =>
      have q0 : q=[] := by
        have z := congrArg List.length t
        simp only [List.length_append,List.length_nil] at z
        cases q with
        | nil => rfl
        | cons a r => simp at z
      simp [q0,chain]
    | cons a r =>
      have h' : chain R (x::a::r) := by simpa [t] using h
      exact chain_right p q (t ▸ h'.2)

theorem chain_join {p q : List V} {x y : V}
    (cp : chain R p) (cq : chain R q)
    (last : p.getLast? = some x) (first : q.head? = some y) (e : R x y) :
    chain R (p++q) := by
  induction p with
  | nil => cases last
  | cons a p ih =>
    cases p with
    | nil =>
      simp at last
      subst a
      exact chain_prepend cq first e
    | cons b p =>
      exact ⟨cp.1,ih cp.2 (by simpa using last)⟩

theorem first_ne_none {p : List V} {x : V} (h : p.head? = some x) : p ≠ [] :=
  fun e => by simp [e] at h

theorem chain_drop_new {x y : V} (p : List V)
    (h : chain (addEdge R x y) p) (absent : x ∉ p ∨ y ∉ p) : chain R p := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    cases p with
    | nil => trivial
    | cons b q =>
      have head : R a b := by
        rcases h.1 with h' | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact h'
        · simp at absent
        · simp at absent
      have tail : x ∉ b::q ∨ y ∉ b::q :=
        absent.elim (fun h => Or.inl (fun m => h (List.mem_cons_of_mem _ m)))
          (fun h => Or.inr (fun m => h (List.mem_cons_of_mem _ m)))
      exact ⟨head,ih h.2 tail⟩

theorem split_new {x y : V} (p : List V)
    (h : chain (addEdge R x y) p) (notOld : ¬ chain R p) :
    (∃ l r, p = l ++ x :: y :: r) ∨ ∃ l r, p = l ++ y :: x :: r := by
  induction p with
  | nil => exact False.elim (notOld trivial)
  | cons a p ih =>
    cases p with
    | nil => exact False.elim (notOld trivial)
    | cons b r =>
      rcases h.1 with head | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases ih h.2 (fun hc => notOld ⟨head,hc⟩) with ⟨l,r,he⟩ | ⟨l,r,he⟩
        · exact Or.inl ⟨a::l,r,congrArg (List.cons a) he⟩
        · exact Or.inr ⟨a::l,r,congrArg (List.cons a) he⟩
      · exact Or.inl ⟨[],r,rfl⟩
      · exact Or.inr ⟨[],r,rfl⟩

theorem addEdge_comm {x y a b : V} :
    addEdge R x y a b ↔ addEdge R y x a b := by
  unfold addEdge
  exact or_congr_right or_comm

theorem rotated_path {x y first last : V} {l r : List V} {ell : Nat}
    (nd : ((l++[x])++(y::r)).Nodup)
    (ch : chain (addEdge R x y) ((l++[x])++(y::r)))
    (hs : ((l++[x])++(y::r)).head? = some first)
    (he : ((l++[x])++(y::r)).getLast? = some last)
    (cl : addEdge R x y last first)
    (ln : ell ≤ ((l++[x])++(y::r)).length) (sz : 3 ≤ ((l++[x])++(y::r)).length) :
    longPath R ell y x := by
  let L := l++[x]
  let T := y::r
  have en : ∀ a ∈ L, ∀ b ∈ T, a ≠ b := (List.pairwise_append.mp nd).2.2
  have ny : y ∉ L := fun m => en y m y (by simp [T]) rfl
  have nx : x ∉ T := fun m => en x (by simp [L]) x m rfl
  have lOld : chain R L := chain_drop_new _ (chain_left L T ch) (Or.inr ny)
  have tOld : chain R T := chain_drop_new _ (chain_right L T ch) (Or.inl nx)
  have ls : L.head? = some first := by
    cases l with
    | nil => exact hs
    | cons a p => exact hs
  have te : T.getLast? = some last := by
    simpa [List.getLast?_append,L,T] using he
  have hclean : R last first := by
    rcases cl with e | ⟨ex,ey⟩ | ⟨ey,ex⟩
    · exact e
    · exact False.elim (nx (ex ▸ getLast_mem te))
    · have lsh : L.head? = some x := ls.trans (congrArg some ex)
      have tsh : T.getLast? = some y := te.trans (congrArg some ey)
      have hL : l = [] := by
        cases l with
        | nil => rfl
        | cons a p =>
          have e : a = x := Option.some.inj lsh
          subst a
          have hd : (x :: (p++[x])).Nodup := (List.pairwise_append.mp nd).1
          exact False.elim ((List.nodup_cons.mp hd).1 (by simp))
      have hT : r = [] := by
        cases r with
        | nil => rfl
        | cons a p =>
          have hmem : y ∈ a :: p := getLast_mem (by simpa [T] using tsh)
          exact False.elim ((List.nodup_cons.mp (List.pairwise_append.mp nd).2.1).1 hmem)
      simp [hL,hT] at sz
  refine ⟨T++L,List.perm_append_comm.nodup nd,chain_join tOld lOld te ls hclean, rfl,?_,?_⟩
  · rw [List.getLast?_append]
    simp [L,List.getLast?_append]
  · simp [L,T] at ln ⊢
    omega

theorem paths_of_added_cycle {x y : V} {ell : Nat}
    (sym : ∀ {u v}, R u v → R v u)
    (free : ¬longCycle R ell) (cy : longCycle (addEdge R x y) ell) :
    longPath R ell x y := by
  obtain ⟨p,a,b,nd,ch,hx,hy,cl,hl,sz⟩ := cy
  by_cases old : chain R p
  · rcases cl with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (free ⟨p,a,b,nd,old,hx,hy,he,hl,sz⟩)
    · exact path_reverse sym ⟨p,nd,old,hx,hy,hl⟩
    · exact ⟨p,nd,old,hx,hy,hl⟩
  · rcases split_new p ch old with ⟨l,r,rfl⟩ | ⟨l,r,rfl⟩
    · apply path_reverse sym
      have eq : l++x::y::r = (l++[x])++(y::r) := by simp [List.append_assoc]
      rw [eq] at nd ch hx hy hl sz
      exact rotated_path nd ch hx hy cl hl sz
    · have adjCh : chain (addEdge R y x) (l++y::x::r) :=
        chain_mono (fun e => addEdge_comm.mp e) _ ch
      have cl' : addEdge R y x b a := addEdge_comm.mp cl
      have eq : l++y::x::r = (l++[y])++(x::r) := by simp [List.append_assoc]
      rw [eq] at nd adjCh hx hy hl sz
      exact rotated_path nd adjCh hx hy cl' hl sz

theorem saturated_iff_paths {k n ell : Nat} (G : HostSubgraph k n) (hmin : 3 ≤ ell) :
    saturated G ell ↔ ¬longCycle G.adj ell ∧
      ∀ x y, x.1 ≠ y.1 → ¬G.adj x y → longPath G.adj ell x y := by
  constructor
  · intro h
    exact ⟨h.1,fun x y hp hn => paths_of_added_cycle G.symmetric h.1 (h.2 x y hp hn)⟩
  · exact fun h => saturated_of_path_witnesses G hmin h.1 h.2

#print axioms paths_of_added_cycle
#print axioms saturated_iff_paths
end LowerPath
end LongCyclePartite