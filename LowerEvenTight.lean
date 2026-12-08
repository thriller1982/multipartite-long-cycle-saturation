import LowerMain

namespace LongCyclePartite
namespace LowerPath

section TightRoutes
variable {V : Type} {R : V → V → Prop}

theorem pointwise_from_equal_sums {f g : V → Nat} {xs : List V}
    (le : ∀ x∈xs,f x≤g x) (eq : (xs.map f).sum=(xs.map g).sum) :
    ∀ x∈xs, f x=g x := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have e := le a (List.mem_cons_self _ _)
    have use : ∀ x∈t, f x≤g x := fun x hx => le x (List.mem_cons_of_mem _ hx)
    have tl : (t.map f).sum≤(t.map g).sum := by
      clear eq ih e le
      induction t with
      | nil => simp
      | cons b r ir =>
        have eb := use b (List.mem_cons_self _ _)
        have tail := ir (fun x hx => use x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons,List.sum_cons]
        omega
    simp only [List.map_cons,List.sum_cons] at eq
    have old : f a=g a := by omega
    have tail : (t.map f).sum=(t.map g).sum := by omega
    intro x h
    rcases List.mem_cons.mp h with rfl|r
    · exact old
    · exact ih use tail x r

theorem tight_parallel_slot {p d : Nat} {serial : Bool}
    (dLe : d≤p) (sOne : serial → 1≤p) (noOne : serial → p=1 → d=0)
    (eq : d+2*(if serial then 1 else 0)=2*p) :
    (serial=false ∧ p=0 ∧ d=0) ∨ (serial=true ∧ p=1 ∧ d=0) ∨
      (serial=true ∧ p=2 ∧ d=2) := by
  cases h : serial with
  | false =>
    simp [h] at eq
    exact Or.inl ⟨rfl,by omega,by omega⟩
  | true =>
    simp [h] at eq
    have lo := sOne h
    by_cases one : p=1
    · exact Or.inr (Or.inl ⟨rfl,one,noOne h one⟩)
    · exact Or.inr (Or.inr ⟨rfl,by omega,by omega⟩)

def countDirect (flag : V → Bool) : List V → Nat
  | a::b::t => (if flag a && flag b then 1 else 0)+countDirect flag (b::t)
  | _ => 0

private theorem route_balance_direct {flag : V → Bool}
    (cover : ∀ {a b}, R a b → flag a || flag b)
    {x y : V} {p : List V} (c : chain R (x::p)) (he : (x::p).getLast?=some y) :
    (x::p).length+highBit flag x+highBit flag y+countDirect flag (x::p) ≤
      2*((x::p).filter flag).length+1 := by
  induction p generalizing x y with
  | nil =>
    have e : x=y := Option.some.inj he
    subst y
    cases t : flag x <;> simp [highBit,countDirect,t]
  | cons a t ih =>
    have w := ih c.2 (by simpa using he)
    have k := cover c.1
    simp only [high_cons_length,List.length_cons,countDirect] at w ⊢
    cases a₁ : flag x <;> cases b₁ : flag a <;> simp [a₁,b₁,highBit] at k w ⊢ <;> omega

private theorem no_direct_chain {flag : V → Bool}
    (cover : ∀ {a b}, R a b → flag a || flag b)
    {l : List V} (c : chain R l) (d : countDirect flag l=0) :
    chain (fun a b => R a b ∧ flag a≠flag b) l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      change (if flag a && flag b then 1 else 0)+countDirect flag (b::t)=0 at d
      have sub : countDirect flag (b::t)=0 := by omega
      refine ⟨⟨c.1,?_⟩,ih c.2 sub⟩
      have e := cover c.1
      cases h : flag a <;> cases g : flag b <;> simp [h,g] at e d ⊢

theorem tight_high_low_path [BEq V] [LawfulBEq V]
    {flag : V → Bool} (cover : ∀ {a b}, R a b → flag a || flag b)
    {X : List V} (ndX : X.Nodup) (listCovers : ∀ x, flag x → x∈X)
    {u v : V} (hu : flag u=true) (hv : flag v=false)
    {p : List V} (nd : p.Nodup) (c : chain R p)
    (hs : p.head?=some u) (he : p.getLast?=some v) (lo : 2*X.length≤p.length) :
    p.length=2*X.length ∧ (∀ x∈X, x∈p.filter flag) ∧
      chain (fun a b => R a b ∧ flag a≠flag b) p := by
  cases p with
  | nil => cases hs
  | cons x q =>
    have xu : x=u := Option.some.inj hs
    subst u
    have h := route_balance_direct @cover c he
    have sub : (List.filter flag (x::q)).length≤X.length :=
      sub_length_left_nodup (nd.filter flag) (fun {z} m => listCovers z (List.mem_filter.mp m).2)
    have uu : highBit flag x=1 := by simp [highBit,hu]
    have vv : highBit flag v=0 := by simp [highBit,hv]
    rw [uu,vv] at h
    have zero : countDirect flag (x::q)=0 := by omega
    have same : (List.filter flag (x::q)).length=X.length := by omega
    refine ⟨by omega,?_,no_direct_chain @cover c zero⟩
    intro z zm
    apply Classical.byContradiction
    intro miss
    have sub' : ∀ {w}, w∈List.filter flag (x::q) → w∈X.erase z := by
      intro w m
      have ne : w≠z := fun e => miss (e ▸ m)
      exact (List.mem_erase_of_ne ne).mpr (listCovers w (List.mem_filter.mp m).2)
    have h' := sub_length_left_nodup (nd.filter flag) @sub'
    rw [same,List.length_erase_of_mem zm] at h'
    have nz : 0<X.length := by cases X <;> simp_all
    omega

end TightRoutes

#print axioms pointwise_from_equal_sums
#print axioms tight_parallel_slot
#print axioms tight_high_low_path
end LowerPath
end LongCyclePartite