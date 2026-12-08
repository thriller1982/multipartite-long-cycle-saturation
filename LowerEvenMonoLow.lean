import LowerEvenMonoHigh

namespace LongCyclePartite
namespace LowerPath

theorem shared_cubic_end_forbids_path {V : Type} {R : V → V → Prop}
    (sym : ∀ {a b}, R a b → R b a) {ell : Nat} (el : 3≤ell)
    {u v x z : V} (xu : R x u) (xv : R x v)
    (cap : ∀ y, R x y → y=u ∨ y=v ∨ y=z)
    {p : List V} (nd : p.Nodup) (c : chain R p)
    (head : p.head?=some u) (tail : p.getLast?=some v)
    (xm : x∈p) (xu' : x≠u) (xv' : x≠v)
    (len : ell+1≤p.length) : longCycle R ell := by
  obtain ⟨l,r,a,b,pEq⟩ := internal_split head tail xm xu' xv'
  subst p
  have same := (List.pairwise_append.mp nd).2.1
  have near := chain_right l _ c
  have ab : a≠b := fun eq => (List.nodup_cons.mp same).1 (by simp [eq])
  have hint : a=u ∨ a=v ∨ b=u ∨ b=v := by
    rcases cap a (sym near.1) with aa|aa|aa
    · exact Or.inl aa
    · exact Or.inr (Or.inl aa)
    · rcases cap b near.2.1 with bb|bb|bb
      · exact Or.inr (Or.inr (Or.inl bb))
      · exact Or.inr (Or.inr (Or.inr bb))
      · exact False.elim (ab (aa.trans bb.symm))
  rcases hint with ae|ae|be|be
  · subst a
    have le := prepend_start_unique nd head
    subst l
    have fin : (x::b::r).getLast?=some v := by simpa using tail
    exact ⟨x::b::r,x,v,(List.nodup_cons.mp nd).2,c.2,rfl,fin,sym xv,
      by simp at len ⊢; omega,by simp at len ⊢; omega⟩
  · subst a
    have deny := append_end_unique (p:=l) nd tail
    cases deny
  · subst b
    have alt : (l++[a,x]++u::r).Nodup := by simpa [List.append_assoc] using nd
    have aH : (l++[a,x]++u::r).head?=some u := by simpa [List.append_assoc] using head
    have deny := prepend_start_unique (p:=l++[a,x]) alt aH
    have ll := congrArg List.length deny
    simp at ll
  · subst b
    have alt : ((l++[a,x])++v::r).Nodup := by simpa [List.append_assoc] using nd
    have last : ((l++[a,x])++v::r).getLast?=some v := by simpa [List.append_assoc] using tail
    have empty := append_end_unique (p:=l++[a,x]) alt last
    subst r
    let pref := l++[a,x]
    have deq : l++[a,x,v]=pref++[v] := by simp [pref,List.append_assoc]
    have ch : chain R (pref++[v]) := deq ▸ c
    have ndi : (pref++[v]).Nodup := deq ▸ nd
    have fh : pref.head?=some u := by
      cases l with
      | nil => exact head
      | cons a t => exact head
    have ft : pref.getLast?=some x := by simp [pref,List.getLast?_append]
    have lo : ell≤pref.length := by simp [pref] at len ⊢; omega
    exact ⟨pref,u,x,(List.pairwise_append.mp ndi).1,chain_left _ _ ch,fh,ft,xu,lo,by omega⟩

theorem tight_core_alternates {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (exactE : ExactEdges G es) (empty : doubleEdges G A es=[])
    (all : ∀ x, x∈vs)
    (mono : ∀ x∈highListOf G A vs, ∀ y∈highListOf G A vs, x.1=y.1) :
    ∀ {x y}, Induced G.adj A x y → Alternates (Induced G.adj A) (coreHigh G A) x y := by
  intro x y e
  refine ⟨e,?_⟩
  have cv := no_double_core_cover exactE empty e
  intro eq
  cases h : coreHigh G A x with
  | false => simp [h,←eq] at cv
  | true =>
    have xh := coreHigh_iff.mp h
    have yh := coreHigh_iff.mp (eq.symm.trans h)
    exact G.partite e.1 (mono x (mem_high_list.mpr ⟨all x,xh.1,xh.2⟩) y
      (mem_high_list.mpr ⟨all y,yh.1,yh.2⟩))

theorem tight_low_neighbors_same_host {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 16≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (tight : ell=2*(highListOf G A vs).length)
    {es : List (CoreV k n×CoreV k n)} (exactE : ExactEdges G es)
    (empty : doubleEdges G A es=[])
    (alt : ∀ {a b}, Induced G.adj A a b → Alternates (Induced G.adj A) (coreHigh G A) a b)
    (cube : ∀ x∈highListOf G A vs, degreeAt (edgeInsideList es A) x=3)
    {u v x : CoreV k n} (xu : Induced G.adj A x u) (xv : Induced G.adj A x v)
    (ul : LowAt (Induced G.adj A) u) (vl : LowAt (Induced G.adj A) v) :
    u.1=v.1 := by
  let B := Induced G.adj A
  let X := highListOf G A vs
  let h := coreHigh G A
  apply Classical.byContradiction
  intro diff
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have uf : h u=false := (coreLow_iff xu.2.2).mpr ul
  have vf : h v=false := (coreLow_iff xv.2.2).mpr vl
  have xh : h x=true := by
    cases f : h x with
    | true => rfl
    | false => exact False.elim ((alt xu).2 (f.trans uf.symm))
  have xm : x∈X := mem_high_list.mpr ⟨all x,(coreHigh_iff.mp xh).1,(coreHigh_iff.mp xh).2⟩
  have ir : ∀ {a b}, B a b → a≠b := fun e n => G.partite e.1 (congrArg Prod.fst n)
  have no : ¬G.adj u v := fun e =>
    (alt ⟨e,xu.2.2,xv.2.2⟩).2 (uf.trans vf.symm)
  obtain ⟨p,pn,pc,ph,pt,pl⟩ := maximal_robust_captures G.symmetric bm xu.2.2 xv.2.2
    (paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff no))
  have cp := chain_mono @alt p pc
  have odd := alternating_odd_count h p cp ph pt (uf.trans vf.symm)
  have zero : highBit h u=0 := by simp [highBit,uf]
  rw [zero] at odd
  have room : ell+1≤p.length := by omega
  have occ : x∈p := by
    apply Classical.byContradiction
    intro miss
    have sub : ∀ {y}, y∈p.filter h → y∈X.erase x := by
      intro y ym
      obtain ⟨yp,yh⟩ := List.mem_filter.mp ym
      have hh := coreHigh_iff.mp yh
      have ne : y≠x := fun eq => miss (eq ▸ yp)
      exact (List.mem_erase_of_ne ne).mpr
        (mem_high_list.mpr ⟨all y,hh.1,hh.2⟩)
    have bd := sub_length_left_nodup (pn.filter h) @sub
    rw [List.length_erase_of_mem xm] at bd
    change ell=2*X.length at tight
    omega
  let E := edgeInsideList es A
  let N := neighborsIn E x
  have en : E.Nodup := edge_inside_nd exactE.1 A
  have orE : ∀ a b, (a,b)∈E → (b,a)∉E :=
    fun a b ha hb => exactE.2.1 _ _ (edge_inside_mem.mp ha).1 (edge_inside_mem.mp hb).1
  have nn : N.Nodup := neighborsIn_nodup en orE x
  have nr : ∀ e∈E,e.1≠e.2 := by
    rintro ⟨a,b⟩ m
    exact ir ((induced_edges_complete exactE A _ _).mpr (Or.inl m))
  have count : N.length=3 := (degree_eq_neighborsIn nr x).symm.trans (cube x xm)
  obtain ⟨z,zm,notOld⟩ := exists_outside_roster (r:=[u,v]) nn (by rw [count]; simp)
  have zu : z≠u := fun h => notOld (by simp [h])
  have zv : z≠v := fun h => notOld (by simp [h])
  have uv : u≠v := fun h => diff (congrArg Prod.fst h)
  have xz := (induced_edges_complete exactE A _ _).mpr (mem_neighborsIn.mp zm)
  have n3 : ([u,v,z] : List (CoreV k n)).Nodup := by simp [uv,zu.symm,zv.symm]
  have support : ∀ y∈([u,v,z] : List (CoreV k n)), B x y := by
    intro y ym
    simp at ym
    rcases ym with rfl|rfl|rfl
    · exact xu
    · exact xv
    · exact xz
  have cap : ∀ y, B x y → y=u ∨ y=v ∨ y=z := by
    simpa using degree_roster_exhaust en orE nr (induced_edges_complete exactE A)
      n3 support (cube x xm)
  obtain ⟨cyc,a,b,nd,c,f,l,cl,lg,sz⟩ := shared_cubic_end_forbids_path @sym (by omega)
    xu xv cap pn pc ph pt occ (ir xu) (ir xv) room
  exact sat.1 ⟨cyc,a,b,nd,chain_mono (fun e => e.1) _ c,f,l,cl.1,lg,sz⟩

#print axioms shared_cubic_end_forbids_path
#print axioms tight_low_neighbors_same_host
end LowerPath
end LongCyclePartite