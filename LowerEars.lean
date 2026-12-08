import LowerWalk

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

def Robust (R : V → V → Prop) (ok : V → Prop) : Prop :=
  ∀ d x y, ok x → ok y → x ≠ d → y ≠ d →
    WalkOn R (fun v => ok v ∧ v ≠ d) x y

def MaximalRobust (R : V → V → Prop) (ok : V → Prop) : Prop :=
  Robust R ok ∧ ∀ more, Robust R more → (∀ v, ok v → more v) → ∀ v, more v → ok v

def Induced (R : V → V → Prop) (ok : V → Prop) (x y : V) : Prop :=
  R x y ∧ ok x ∧ ok y

theorem ear_preserves {ok : V → Prop} (sym : ∀ {i j}, R i j → R j i)
    (rob : Robust R ok)
    {p : List V} {a b : V} (nd : p.Nodup) (chainP : chain R p)
    (hs : p.head? = some a) (he : p.getLast? = some b)
    (ao : ok a) (bo : ok b) :
    Robust R (fun x => ok x ∨ x∈p) := by
  intro d x y hx hy xd yd
  let pass := fun z => (ok z ∨ z ∈ p) ∧ z≠d
  have access : ∀ v, (ok v ∨ v∈p) → v≠d →
      ∃ s, ok s ∧ s≠d ∧ WalkOn R pass v s := by
    intro v hv vd
    rcases hv with hv|hm
    · exact ⟨v,hv,vd,walk_refl ⟨Or.inl hv,vd⟩⟩
    · rcases reaches_an_end_avoiding sym nd chainP hs he hm vd with h|h
      · exact ⟨a,ao,(walk_ends h).2.2,walk_mono h (fun z hz => ⟨Or.inr hz.1,hz.2⟩)⟩
      · exact ⟨b,bo,(walk_ends h).2.2,walk_mono h (fun z hz => ⟨Or.inr hz.1,hz.2⟩)⟩
  obtain ⟨u,uu,ud,wu⟩ := access x hx xd
  obtain ⟨v,vv,vd,wv⟩ := access y hy yd
  exact walk_trans (walk_trans wu (walk_mono (rob d u v uu vv ud vd)
    (fun z h => ⟨Or.inl h.1,h.2⟩))) (walk_symm sym wv)

theorem ear_of_external_vertex {ok : V → Prop}
    {p : List V} {a b : V} (nd : p.Nodup) (ch : chain R p)
    (hs : p.head? = some a) (he : p.getLast? = some b)
    (ao : ok a) (bo : ok b)
    (has : ∃ v ∈ p, ¬ok v) :
    ∃ (q : List V) (x y z : V),
      q.Nodup ∧ chain R q ∧ q.head? = some x ∧ q.getLast? = some y ∧
        ok x ∧ ok y ∧ z ∈ q ∧ ¬ok z := by
  obtain ⟨l,s,z,eq,zn,inside⟩ := split_first_bad ok has
  have lne : l≠[] := by
    intro l0
    have za : z=a := Option.some.inj (by simpa [eq,l0] using hs)
    exact zn (za ▸ ao)
  obtain ⟨x,lx⟩ := some_last_of_nonempty lne
  have xe : ok x := inside x (getLast_mem lx)
  have both : (z::s).getLast? = some b := by
    have ee := he
    rw [eq,List.getLast?_append] at ee
    cases t : (z::s).getLast? with
    | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp t))
    | some w => simpa [t] using ee
  obtain ⟨mid,r,y,eq2,yn,_⟩ := split_first_bad (fun t => ¬ok t)
    ⟨b,getLast_mem both,fun e => e bo⟩
  have midne : mid≠[] := by
    intro m0
    have zy : z=y := Option.some.inj (by simpa [m0] using congrArg List.head? eq2)
    exact yn (zy ▸ zn)
  obtain ⟨l₀,el⟩ := List.getLast?_eq_some_iff.mp lx
  let Q := x::(mid++[y])
  have full : p = l₀++(Q++r) := by rw [eq,eq2,el]; simp [Q,List.append_assoc]
  have sp : p.Nodup := nd
  have np : Q.Nodup := by
    rw [full] at sp
    exact (List.pairwise_append.mp (List.pairwise_append.mp sp).2.1).1
  have cp : chain R Q := by
    rw [full] at ch
    exact chain_left _ _ (chain_right _ _ ch)
  have zm : z∈mid := by
    cases mid with
    | nil => cases midne rfl
    | cons h t =>
      have hz : z=h := Option.some.inj (by simpa using congrArg List.head? eq2)
      simp [hz]
  refine ⟨Q,x,y,z,np,cp,rfl,?_,xe,Classical.byContradiction yn,?_,zn⟩
  · change ((x::mid)++[y]).getLast? = some y
    rw [List.getLast?_append]; rfl
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ zm)

theorem maximal_robust_contains_path {ok : V → Prop} (sym : ∀ {i j}, R i j → R j i)
    (max : MaximalRobust R ok)
    {p : List V} {a b : V} (nd : p.Nodup) (ch : chain R p)
    (hs : p.head? = some a) (he : p.getLast? = some b)
    (ao : ok a) (bo : ok b) : ∀ v ∈ p, ok v := by
  intro v vm
  apply Classical.byContradiction
  intro vn
  obtain ⟨q,x,y,z,nn,cc,ss,tt,xo,yo,zm,zn⟩ :=
    ear_of_external_vertex nd ch hs he ao bo ⟨v,vm,vn⟩
  exact zn (max.2 _ (ear_preserves sym max.1 nn cc ss tt xo yo)
    (fun _ q => Or.inl q) z (Or.inr zm))

theorem chain_induced {ok : V → Prop} :
    ∀ p : List V, chain R p → (∀ x ∈ p, ok x) → chain (Induced R ok) p
  | [],_,_ => trivial
  | [_],_,_ => trivial
  | x::y::q,c,all =>
    ⟨⟨c.1,all x (by simp),all y (by simp)⟩,
      chain_induced (y::q) c.2 (fun z hz => all z (List.mem_cons_of_mem _ hz))⟩

theorem maximal_robust_captures {ok : V → Prop} (sym : ∀ {i j}, R i j → R j i)
    (max : MaximalRobust R ok) {a b : V} {ell : Nat}
    (ao : ok a) (bo : ok b) (path : longPath R ell a b) :
    longPath (Induced R ok) ell a b := by
  obtain ⟨p,nd,ch,hs,he,len⟩ := path
  have ip := maximal_robust_contains_path sym max nd ch hs he ao bo
  exact ⟨p,nd,chain_induced p ch ip,hs,he,len⟩

#print axioms ear_preserves
#print axioms maximal_robust_captures
end LowerPath
end LongCyclePartite