import LowerContact

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem robust_union_with_detour {A B : V → Prop} (sym : ∀ {i j}, R i j → R j i)
    (ra : Robust R A) (rb : Robust R B)
    {j a b : V} (ja : A j) (jb : B j) (aa : A a) (bb : B b)
    {p : List V} (pn : p.Nodup) (pc : chain R p)
    (hs : p.head? = some a) (he : p.getLast? = some b) (jn : j∉p) :
    Robust R (fun x => A x ∨ B x ∨ x∈p) := by
  intro d x y hx hy xd yd
  let ok := fun u => (A u ∨ B u ∨ u∈p) ∧ u≠d
  have left : ∀ {u v}, A u → A v → u≠d → v≠d → WalkOn R ok u v :=
    fun hu hv ud vd => walk_mono (ra d _ _ hu hv ud vd) (fun _ h => ⟨Or.inl h.1,h.2⟩)
  have right : ∀ {u v}, B u → B v → u≠d → v≠d → WalkOn R ok u v :=
    fun hu hv ud vd => walk_mono (rb d _ _ hu hv ud vd) (fun _ h => ⟨Or.inr (Or.inl h.1),h.2⟩)
  have am := mem_first hs
  have bm := getLast_mem he
  have base : ∀ {u v}, A u ∨ B u → A v ∨ B v → u≠d → v≠d → WalkOn R ok u v := by
    intro u v hu hv ud vd
    have cross : ∀ {r s}, A r → B s → r≠d → s≠d → WalkOn R ok r s := by
      intro r s rA sB rd sd
      by_cases dj : d=j
      · subst d
        have ad : a≠j := fun e => jn (e ▸ am)
        have bd : b≠j := fun e => jn (e ▸ bm)
        have mid : WalkOn R ok a b := ⟨p,pc,hs,he,fun v vm => ⟨Or.inr (Or.inr vm),
          fun eq => jn (eq ▸ vm)⟩⟩
        exact walk_trans (left rA aa rd ad) (walk_trans mid (right bb sB bd sd))
      · have jd : j≠d := Ne.symm dj
        exact walk_trans (left rA ja rd jd) (right jb sB jd sd)
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact left hu hv ud vd
    · exact cross hu hv ud vd
    · exact walk_symm sym (cross hv hu vd ud)
    · exact right hu hv ud vd
  have access : ∀ u, (A u ∨ B u ∨ u∈p) → u≠d →
      ∃ v, (A v ∨ B v) ∧ v≠d ∧ WalkOn R ok u v := by
    intro u hu ud
    rcases hu with ux|ux|up
    · exact ⟨u,Or.inl ux,ud,walk_refl ⟨Or.inl ux,ud⟩⟩
    · exact ⟨u,Or.inr ux,ud,walk_refl ⟨Or.inr (Or.inl ux),ud⟩⟩
    · rcases reaches_an_end_avoiding sym pn pc hs he up ud with h|h
      · exact ⟨a,Or.inl aa,(walk_ends h).2.2,walk_mono h (fun _ o => ⟨Or.inr (Or.inr o.1),o.2⟩)⟩
      · exact ⟨b,Or.inr bb,(walk_ends h).2.2,walk_mono h (fun _ o => ⟨Or.inr (Or.inr o.1),o.2⟩)⟩
  obtain ⟨u,ua,ud,wu⟩ := access x hx xd
  obtain ⟨v,va,vd,wv⟩ := access y hy yd
  exact walk_trans (walk_trans wu (base ua va ud vd)) (walk_symm sym wv)

theorem overlap_separates {A B : V → Prop} (sym : ∀ {i k}, R i k → R k i)
    (maxA : MaximalRobust R A) (robB : Robust R B)
    {j a b : V} (ja : A j) (jb : B j) (aa : A a) (bb : B b) (nb : ¬A b)
    {p : List V} (pn : p.Nodup) (pc : chain R p)
    (hs : p.head? = some a) (he : p.getLast? = some b) :
    j∈p := by
  apply Classical.byContradiction
  intro ne
  exact nb (maxA.2 _ (robust_union_with_detour sym maxA.1 robB ja jb aa bb pn pc hs he ne)
    (fun _ h => Or.inl h) b (Or.inr (Or.inl bb)))

theorem overlap_route_bound [BEq V] [LawfulBEq V] {A B : V → Prop}
    (sym : ∀ {i j}, R i j → R j i) (maxA : MaximalRobust R A) (maxB : MaximalRobust R B)
    {xs ys : List V} (xn : xs.Nodup) (yn : ys.Nodup)
    (ax : ∀ u, A u → u∈xs) (by' : ∀ u, B u → u∈ys)
    {j a b : V} (ja : A j) (jb : B j) (aa : A a) (bb : B b) (nb : ¬A b)
    {ell : Nat} (path : longPath R ell a b) :
    ell+1 ≤ xs.length+ys.length := by
  obtain ⟨p,nd,ch,hx,hy,len⟩ := path
  have jm := overlap_separates sym maxA maxB.1 ja jb aa bb nb nd ch hx hy
  obtain ⟨l,r,eq⟩ := List.append_of_mem jm
  let L := l++[j]
  let T := j::r
  have full : p=L++r := by simp [L,eq,List.append_assoc]
  have cL := chain_left L r (full ▸ ch)
  have cT := chain_right l T (eq ▸ ch)
  have nL := (List.pairwise_append.mp (full ▸ nd)).1
  have nT := (List.pairwise_append.mp (eq ▸ nd)).2.1
  have lStart : L.head? = some a := by
    cases l with
    | nil => simpa [eq,L] using hx
    | cons x q => simpa [eq,L] using hx
  have lEnd : L.getLast? = some j := by
    change (l++[j]).getLast? = some j
    rw [List.getLast?_append]; rfl
  have tEnd : T.getLast? = some b := by
    have h := hy
    rw [eq,List.getLast?_append] at h
    change T.getLast?.or l.getLast? = some b at h
    cases hz : T.getLast? with
    | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp hz))
    | some z => simpa [hz] using h
  have hL := maximal_robust_contains_path sym maxA nL cL lStart lEnd aa ja
  have hT := maximal_robust_contains_path sym maxB nT cT rfl tEnd jb bb
  have s1 := EdgeLists.subLength nL xn (fun {u} hu => ax u (hL u hu))
  have s2 := EdgeLists.subLength nT yn (fun {u} hu => by' u (hT u hu))
  simp [eq,L,T] at len s1 s2
  omega

#print axioms overlap_separates
#print axioms overlap_route_bound
end LowerPath
end LongCyclePartite