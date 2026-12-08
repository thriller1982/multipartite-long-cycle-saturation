import ResidueCutCore

namespace LongCyclePartite.ResidueThreeCut
open LowerPath

variable {V : Type} [BEq V] [LawfulBEq V]

def allColor (f : V → Bool) (b : Bool) (l : List V) : Prop :=
  ∀ x∈l, f x=b

def FullSideImpossible (R : V→V→Prop) (f : V→Bool) (C : List (V×V)) (side : Bool)
    (capacity : Nat) : Prop :=
  ∀ ⦃x y⦄, (∃ a, (if side then (x,a) else (a,x))∈C) →
    (∃ b, (if side then (y,b) else (b,y))∈C) →
    ∀ ⦃l : List V⦄, l.Nodup → chain R l → l.head?=some x → l.getLast?=some y →
    allColor f side l → capacity≤l.length → False

theorem cut_three_forbids {R : V→V→Prop} (sym : ∀ {x y},R x y→R y x)
    (f : V→Bool) (C : List (V×V)) (cap : Bool→Nat)
    (cl : C.length≤3)
    (ports : ∀ e∈C, f e.1=true ∧ f e.2=false)
    (size : ∀ side, 2 ≤ cap side)
    (bounded : ∀ side ⦃l : List V⦄, l.Nodup → allColor f side l → l.length≤cap side)
    (bad : ∀ side,FullSideImpossible R f C side (cap side)) :
    ¬longCycle (restricted R f C) (cap true+cap false-1) := by
  have aux : ∀ T : List (V×V), (∀ e∈T,e∈C) → T.length≤3 →
      ¬longCycle (restricted R f T) (cap true+cap false-1) := by
    intro T
    induction T with
    | nil =>
      intro _ _ cycle
      obtain ⟨p,a,b,nd,c,h,_,_,lo,_⟩ := cycle
      have no : switchCount f p=0 := by have hb := restricted_switch_bound nd c; simpa using hb
      have all := mono_switch_none f h no
      have len := bounded (f a) nd all
      have atL := size true
      have atR := size false
      cases fa : f a <;> rw [fa] at len <;> omega
    | cons e T ih =>
      intro sub len cycle
      obtain ⟨u,v⟩ := e
      have uvC := sub (u,v) (by simp)
      have uv := ports (u,v) uvC
      have no := ih (fun t tm => sub t (List.mem_cons_of_mem _ tm)) (by simp at len; omega)
      have mono {a b} (h : restricted R f ((u,v)::T) a b) :
          addEdge (restricted R f T) u v a b := by
        rcases h.2 with eq|g
        · exact Or.inl ⟨h.1,Or.inl eq⟩
        · rcases List.mem_cons.mp g with k|k
          · by_cases hh : f a=true
            · exact Or.inr (Or.inl (by simpa [crossKey,hh] using k))
            · have s : (b,a)=(u,v) := by simpa [crossKey,hh] using k
              exact Or.inr (Or.inr ⟨congrArg Prod.snd s,congrArg Prod.fst s⟩)
          · exact Or.inl ⟨h.1,Or.inr k⟩
      obtain ⟨p,a,b,pn,pc,ph,pt,close,lo,min⟩ := cycle
      have expanded : longCycle (addEdge (restricted R f T) u v) (cap true+cap false-1) :=
        ⟨p,a,b,pn,chain_mono @mono p pc,ph,pt,mono close,lo,min⟩
      obtain ⟨w,wn,wc,wh,wt,wl⟩ := paths_of_added_cycle (restricted_symm @sym) no expanded
      have cc := restricted_switch_bound wn wc
      have mod := switch_count_mod f wh wt
      have odd : switchCount f w%2=1 := by simpa [uv.1,uv.2] using mod
      have only : switchCount f w≤1 := by simp at len; omega
      obtain ⟨l,r,rr,lh,rt,lf,rf⟩ := one_switch_split f wh wt uv.1 uv.2 only
      subst w
      have links := List.pairwise_append.mp wn
      have nonL : l≠[] := by intro h; rw [h] at lh; cases lh
      have exR : ∃ a,r.head?=some a := by
        cases r with
        | nil => cases rt
        | cons a t => exact ⟨a,rfl⟩
      obtain ⟨x,lx⟩ := some_last_of_nonempty nonL
      obtain ⟨y,ry⟩ := exR
      have xy := join_boundary wc lx ry
      have xf := lf x (getLast_mem lx)
      have yf := rf y (mem_first ry)
      have q : (x,y)∈C := by
        have ne : f x≠f y := by simp [xf,yf]
        have h := xy.2.resolve_left ne
        exact sub (x,y) (List.mem_cons_of_mem _ (by simpa [crossKey,xf] using h))
      have Ll := bounded true links.1 lf
      have Rr := bounded false links.2.1 rf
      have Lc := chain_mono (fun e => e.1) l (chain_left l r wc)
      have Rc := chain_mono (fun e => e.1) r (chain_right l r wc)
      by_cases eq : cap true≤l.length
      · exact bad true ⟨v,uvC⟩ ⟨y,q⟩ links.1 Lc lh lx lf eq
      · exact bad false ⟨x,q⟩ ⟨u,uvC⟩ links.2.1 Rc ry rt rf (by simp at wl; omega)
  exact aux C (fun _ e => e) cl

theorem model_cut_forbids {R : V→V→Prop} (sym : ∀ {x y},R x y→R y x)
    (f : V→Bool) (C : List (V×V)) (cap : Bool→Nat) (cl : C.length≤3)
    (ports : ∀ e∈C, f e.1=true ∧ f e.2=false)
    (crosses : ∀ {a b}, R a b → f a≠f b → crossKey f (a,b)∈C)
    (size : ∀ side, 2 ≤ cap side)
    (bounded : ∀ side ⦃l : List V⦄, l.Nodup → allColor f side l → l.length≤cap side)
    (bad : ∀ side,FullSideImpossible R f C side (cap side)) :
    ¬longCycle R (cap true+cap false-1) := by
  intro cyc
  apply cut_three_forbids @sym f C cap cl ports size bounded bad
  have mono {a b} (e : R a b) : restricted R f C a b := by
    by_cases h : f a=f b
    · exact ⟨e,Or.inl h⟩
    · exact ⟨e,Or.inr (crosses e h)⟩
  obtain ⟨p,a,b,pn,pc,ph,pt,close,lo,min⟩ := cyc
  exact ⟨p,a,b,pn,chain_mono @mono p pc,ph,pt,mono close,lo,min⟩

#print axioms cut_three_forbids
#print axioms model_cut_forbids
end LongCyclePartite.ResidueThreeCut

