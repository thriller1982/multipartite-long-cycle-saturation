import OneChord
namespace LongCyclePartite
namespace OneChord
open Alternating (enum enum_mem enum_nodup cells nodup_cells nodup_add_last)
variable {h : Nat}

abbrev Core (h : Nat) := Sum (Fin h) (Fin (h+2))

def bzero (h : Nat) : Fin (h+2) := ⟨0, by omega⟩
def bone (h : Nat) : Fin (h+2) := ⟨1, by omega⟩

theorem zero_ne_one (h : Nat) : bzero h ≠ bone h := by
  intro e
  have v := congrArg Fin.val e
  change 0 = 1 at v
  omega

abbrev R (h : Nat) : Core h → Core h → Prop := edge (bzero h) (bone h)

theorem rstep : R h (.inr (bzero h)) (.inr (bone h)) :=
  Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem alternating_avoiding (hp : 0 < h) (b z e : Fin (h+2))
    (bz : b ≠ z) (be : b ≠ e) (ze : z ≠ e) :
    ∃ p : List (Core h), p.Nodup ∧ chain Alternating.adj p ∧
      p.head? = some (.inr b) ∧ p.getLast? = some (.inr z) ∧
      p.length = 2*h+1 ∧ Sum.inr e ∉ p := by
  let a : Fin h := ⟨0,hp⟩
  let xs := (enum h).erase a
  let y₀ := (enum (h+2)).erase b
  let y₁ := y₀.erase z
  let ys := y₁.erase e
  have n₀ : y₀.Nodup := (enum_nodup _).erase _
  have n₁ : y₁.Nodup := n₀.erase _
  have ny := n₁.erase e
  have zm : z ∈ y₀ := ((enum_nodup (h+2)).mem_erase_iff.mpr ⟨bz.symm,enum_mem z⟩)
  have em : e ∈ y₁ := n₀.mem_erase_iff.mpr ⟨ze.symm,
    (enum_nodup _).mem_erase_iff.mpr ⟨be.symm, enum_mem e⟩⟩
  have yl : ys.length = h-1 := by
    simp [ys,y₁,y₀,List.length_erase_of_mem em,List.length_erase_of_mem zm,
      List.length_erase_of_mem (enum_mem b)]
  have xl : xs.length = h-1 := by simp [xs,List.length_erase_of_mem (enum_mem a)]
  let ps := xs.zip ys
  have eqLen := xl.trans yl.symm
  have ha := List.map_fst_zip xs ys (Nat.le_of_eq eqLen)
  have hb := List.map_snd_zip xs ys (Nat.le_of_eq eqLen.symm)
  change ps.map Prod.fst = xs at ha
  change ps.map Prod.snd = ys at hb
  have notA : a ∉ xs := List.Nodup.not_mem_erase (enum_nodup _)
  have notB : b ∉ ys := fun hm =>
    List.Nodup.not_mem_erase (enum_nodup _) (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
  have notZ : z ∉ ys := fun hm => List.Nodup.not_mem_erase n₀ (List.mem_of_mem_erase hm)
  have notE : e ∉ ys := List.Nodup.not_mem_erase n₁
  refine ⟨.inr b :: cells (ps++[(a,z)]),?_,Alternating.chain_start _ _,rfl,
    Alternating.getLast_start_append _ _ _ _,?_,?_⟩
  · apply List.nodup_cons.mpr
    constructor
    · simp [hb,notB,bz]
    · apply nodup_cells
      · simpa [ha] using nodup_add_last xs a notA ((enum_nodup _).erase _)
      · simpa [hb] using nodup_add_last ys z notZ ny
  · simp [ps,xl,yl]; omega
  · simp [hb,notE,be.symm,ze.symm]

theorem right_right (hp : 0 < h) (b z : Fin (h+2)) (bz : b ≠ z) :
    longPath (R h) (2*h+1) (.inr b) (.inr z) := by
  let e : Fin (h+2) := if b.val ≠ 0 ∧ z.val ≠ 0 then ⟨0, by omega⟩
    else if b.val ≠ 1 ∧ z.val ≠ 1 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have bv := b.isLt
  have zv := z.isLt
  have be : b ≠ e := by
    intro eq
    have ee := congrArg Fin.val eq
    by_cases b0 : b.val = 0 <;> by_cases z0 : z.val = 0 <;>
      by_cases b1 : b.val = 1 <;> by_cases z1 : z.val = 1 <;>
      simp [e,b0,z0,b1,z1] at ee <;> omega
  have ze : z ≠ e := by
    intro eq
    have ee := congrArg Fin.val eq
    by_cases b0 : b.val = 0 <;> by_cases z0 : z.val = 0 <;>
      by_cases b1 : b.val = 1 <;> by_cases z1 : z.val = 1 <;>
      simp [e,b0,z0,b1,z1] at ee <;> omega
  obtain ⟨p,nd,ch,hb,hz,len,_⟩ := alternating_avoiding hp b z e bz be ze
  exact ⟨p,nd,by simpa using chain_map id (R:=R h) (fun e => Or.inl e) p ch,hb,hz,by omega⟩

theorem missing_core_path (hp : 0 < h) (z : Fin (h+2))
    (z0 : z ≠ bzero h) (z1 : z ≠ bone h) :
    longPath (R h) (2*h+2) (.inr z) (.inr (bzero h)) := by
  obtain ⟨p,nd,ch,hs,he,len,abs⟩ :=
    alternating_avoiding hp z (bone h) (bzero h) z1 z0 (zero_ne_one h).symm
  have ch' : chain (R h) p := by
    simpa using chain_map id (R:=R h) (fun e => Or.inl e) p ch
  refine ⟨p++[.inr (bzero h)],nodup_add_last p _ abs nd,
    chain_append_one ch' he (symm rstep),?_,?_,by simp [len]⟩
  · cases p with
    | nil => cases hs
    | cons x q => exact hs
  · rw [List.getLast?_append]; rfl

private theorem lift_chain (p : List (Core h)) (c : chain Alternating.adj p) :
    chain (R h) p := by
  simpa using chain_map id (R:=R h) (fun e => Or.inl e) p c

private theorem suffix (xs : List (Fin h)) (ys : List (Fin (h+2)))
    (ax : xs.Nodup) (by' : ys.Nodup) (size : xs.length ≤ ys.length)
    (b : Fin (h+2)) (z : Fin h) (bn : b ∉ ys) (zn : z ∉ xs) :
    ∃ p : List (Core h), p.Nodup ∧ chain (R h) p ∧ p.head? = some (.inr b) ∧
      p.getLast? = some (.inl z) ∧ 2*xs.length+2 ≤ p.length ∧
      (∀ a, a ∉ xs → a ≠ z → Sum.inl a ∉ p) ∧
      (∀ e, e ∉ ys → e ≠ b → Sum.inr e ∉ p) := by
  let ys' := ys.take xs.length
  have eqLen : xs.length = ys'.length := by simp [ys',Nat.min_eq_left size]
  let ps := xs.zip ys'
  have ha := List.map_fst_zip xs ys' (Nat.le_of_eq eqLen)
  have hb := List.map_snd_zip xs ys' (Nat.le_of_eq eqLen.symm)
  change ps.map Prod.fst = xs at ha
  change ps.map Prod.snd = ys' at hb
  have ysub := List.take_sublist xs.length ys
  have plen : ps.length = xs.length := by simp [ps,← eqLen]
  let p : List (Core h) := .inr b :: (cells ps ++ [.inl z])
  refine ⟨p,?_,lift_chain p (Alternating.chain_finish _ _ _),rfl,?_,?_,?_,?_⟩
  · change ((Sum.inr b :: cells ps) ++ [Sum.inl z]).Nodup
    apply nodup_add_last
    · simp [ha,zn]
    · apply List.nodup_cons.mpr
      refine ⟨?_,?_⟩
      · intro hm
        have mm := (Alternating.mem_right _ _).mp hm
        rw [hb] at mm
        exact bn (ysub.subset mm)
      · exact nodup_cells _ (ha.symm ▸ ax) (hb.symm ▸ by'.sublist ysub)
  · change ((Sum.inr b :: cells ps) ++ [Sum.inl z]).getLast? = _
    rw [List.getLast?_append]; rfl
  · simp [p,plen]
  · intro a na nz
    simp [p,ha,na,nz]
  · intro e ne eb
    have ne' : e ∉ ys' := fun hm => ne (ysub.subset hm)
    simp [p,hb,ne',eb]

private theorem pair_first (hp : 0 < h) (s t : Fin (h+2)) (st : s ≠ t)
    (e : R h (.inr s) (.inr t)) (z : Fin h) :
    longPath (R h) (2*h+1) (.inr s) (.inl z) := by
  let xs := (enum h).erase z
  let y₀ := (enum (h+2)).erase s
  let ys := y₀.erase t
  have ny := (enum_nodup (h+2)).erase s
  have tm : t ∈ y₀ := (enum_nodup _).mem_erase_iff.mpr ⟨st.symm,enum_mem t⟩
  have xlen : xs.length = h-1 := by simp [xs,List.length_erase_of_mem (enum_mem z)]
  have ylen : ys.length = h := by
    simp [ys,y₀,List.length_erase_of_mem tm,List.length_erase_of_mem (enum_mem s)]
  have sn : s ∉ ys := fun hm =>
    List.Nodup.not_mem_erase (enum_nodup _) (List.mem_of_mem_erase hm)
  obtain ⟨p,nd,ch,hs,he,len,_,abs⟩ := suffix xs ys ((enum_nodup _).erase z) (ny.erase t)
    (by omega) t z (List.Nodup.not_mem_erase ny) (List.Nodup.not_mem_erase (enum_nodup _))
  refine ⟨.inr s :: p,List.nodup_cons.mpr ⟨abs s sn st,nd⟩,
    chain_prepend ch hs e,rfl,?_,?_⟩
  · rw [List.getLast?_cons,he]; rfl
  · simp; omega

theorem right_left (hp : 2 ≤ h) (b : Fin (h+2)) (z : Fin h) :
    longPath (R h) (2*h+1) (.inr b) (.inl z) := by
  by_cases b0 : b = bzero h
  · subst b
    exact pair_first (by omega) _ _ (zero_ne_one h) rstep z
  by_cases b1 : b = bone h
  · subst b
    exact pair_first (by omega) _ _ (zero_ne_one h).symm (symm rstep) z
  let s := bzero h
  let t := bone h
  let a : Fin h := if z.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have az : a ≠ z := by
    intro e
    have v := congrArg Fin.val e
    by_cases hz : z.val = 0 <;> simp [a,hz] at v <;> omega
  let x₀ := (enum h).erase z
  let xs := x₀.erase a
  let y₀ := (enum (h+2)).erase b
  let y₁ := y₀.erase s
  let ys := y₁.erase t
  have nx := (enum_nodup h).erase z
  have ny₀ := (enum_nodup (h+2)).erase b
  have ny₁ := ny₀.erase s
  have am : a ∈ x₀ := (enum_nodup _).mem_erase_iff.mpr ⟨az,enum_mem a⟩
  have sm : s ∈ y₀ := (enum_nodup _).mem_erase_iff.mpr ⟨Ne.symm b0,enum_mem s⟩
  have tm : t ∈ y₁ := ny₀.mem_erase_iff.mpr ⟨(zero_ne_one h).symm,
    (enum_nodup _).mem_erase_iff.mpr ⟨Ne.symm b1,enum_mem t⟩⟩
  have xlen : xs.length = h-2 := by
    simp [xs,x₀,List.length_erase_of_mem am,List.length_erase_of_mem (enum_mem z)]
    omega
  have ylen : ys.length = h-1 := by
    simp [ys,y₁,y₀,List.length_erase_of_mem tm,List.length_erase_of_mem sm,
      List.length_erase_of_mem (enum_mem b)]
  have sn : s ∉ ys := fun hm => List.Nodup.not_mem_erase ny₀ (List.mem_of_mem_erase hm)
  have bn : b ∉ ys := fun hm =>
    List.Nodup.not_mem_erase (enum_nodup _) (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
  have zn : z ∉ xs := fun hm =>
    List.Nodup.not_mem_erase (enum_nodup _) (List.mem_of_mem_erase hm)
  obtain ⟨p,nd,ch,hs,he,len,absA,absB⟩ := suffix xs ys (nx.erase a) (ny₁.erase t)
    (by omega) t z (List.Nodup.not_mem_erase ny₁) zn
  have nA := absA a (List.Nodup.not_mem_erase nx) az
  have nS := absB s sn (zero_ne_one h)
  have nB := absB b bn b1
  refine ⟨.inr b :: .inl a :: .inr s :: p,?_,
    ⟨Or.inl trivial, Or.inl trivial, chain_prepend ch hs rstep⟩,rfl,?_,?_⟩
  · simp [nA,nS,nB,nd,b0]
  · simp [List.getLast?_cons,he]
  · simp; omega

#print axioms right_left

#print axioms missing_core_path
end OneChord
end LongCyclePartite