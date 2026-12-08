import LowerLargeExist

namespace LongCyclePartite
namespace LowerPath

theorem sub_length_left_nodup {V : Type} [BEq V] [LawfulBEq V]
    {l r : List V} (nd : l.Nodup) (sub : ∀ {x}, x∈l → x∈r) : l.length≤r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
    have ar : a∈r := sub (List.mem_cons_self _ _)
    have tt : ∀ {x}, x∈t → x∈r.erase a := by
      intro x hx
      have ne : x≠a := fun e => nm (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hx))
    have L := ih nn @tt
    rw [List.length_erase_of_mem ar] at L
    have pos : 0<r.length := by cases r <;> simp_all
    simp only [List.length_cons]
    omega

theorem exists_outside_roster {V : Type} [BEq V] [LawfulBEq V]
    {xs r : List V} (nd : xs.Nodup) (len : r.length<xs.length) :
    ∃ x∈xs, x∉r := by
  apply Classical.byContradiction
  intro no
  have sub : ∀ {x}, x∈xs → x∈r := by
    intro x h
    exact Classical.byContradiction (fun n => no ⟨x,h,n⟩)
  have bd := sub_length_left_nodup nd @sub
  omega

theorem high_low_allowed_nonedge {k n : Nat} {G : HostSubgraph k n}
    {B : Vertex k n → Vertex k n → Prop}
    (sym : ∀ {a b}, B a b → B b a)
    (part : ∀ {a b}, B a b → G.adj a b)
    {X Y : List (Vertex k n)} (Xnd : X.Nodup) (large : 5≤X.length)
    (yNonempty : ∃ y, y∈Y)
    (degreeLow : ∀ y∈Y, ∃ a b, NeighborPair B y a b)
    (degreeHigh : ∀ x∈X, ∃ a b c, B x a ∧ B x b ∧ B x c ∧
      a≠b ∧ a≠c ∧ b≠c ∧ (a∈X∨a∈Y) ∧ (b∈X∨b∈Y) ∧ (c∈X∨c∈Y)) :
    ∃ x∈X, ∃ y∈Y, x.1≠y.1 ∧ ¬B x y := by
  apply Classical.byContradiction
  intro no
  have color : ∀ x∈X, ∀ y∈Y, ¬B x y → x.1=y.1 := by
    intro x hx y hy ne
    exact Classical.byContradiction (fun e => no ⟨x,hx,y,hy,e,ne⟩)
  obtain ⟨y₀,y₀m⟩ := yNonempty
  obtain ⟨u,v,deg⟩ := degreeLow y₀ y₀m
  have sameLow : ∀ y∈Y, y.1=y₀.1 := by
    intro y ym
    obtain ⟨a,b,dy⟩ := degreeLow y ym
    obtain ⟨t,tm,h⟩ := exists_outside_roster (r:=[u,v,a,b]) Xnd (by simp; omega)
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at h
    have c0 := color t tm y₀ y₀m (fun e => (deg.2 t (sym e)).elim h.1 h.2.1)
    have c1 := color t tm y ym (fun e => (dy.2 t (sym e)).elim h.2.2.1 h.2.2.2)
    exact c1.symm.trans c0
  obtain ⟨x,xm,xb⟩ := exists_outside_roster (r:=[u,v]) Xnd (by simp; omega)
  have xx : x.1=y₀.1 := by
    apply color x xm y₀ y₀m
    intro h
    rcases deg.2 x (sym h) with e|e <;> exact xb (by simp [e])
  have neighbor : ∀ w, B x w → (w∈X∨w∈Y) → w=u ∨ w=v := by
    intro w e wm
    have ne : w.1≠y₀.1 := fun h => G.partite (part e) (xx.trans h.symm)
    rcases wm with m|m
    · have ad : B w y₀ := Classical.byContradiction (fun h => ne (color w m y₀ y₀m h))
      exact deg.2 w (sym ad)
    · exact False.elim (ne (sameLow w m))
  obtain ⟨a,b,c,xa,xb,xc,ab,ac,bc,am,bm,cm⟩ := degreeHigh x xm
  have na : ([a,b,c] : List (Vertex k n)).Nodup := by simp [ab,ac,bc]
  have sub : ∀ {w}, w∈([a,b,c] : List (Vertex k n)) → w∈([u,v] : List (Vertex k n)) := by
    intro w h
    simp at h ⊢
    rcases h with ha|hb|hc
    · subst w; exact neighbor a xa am
    · subst w; exact neighbor b xb bm
    · subst w; exact neighbor c xc cm
  have bd := sub_length_left_nodup na @sub
  simp at bd

theorem high_low_allowed_in_block {k n : Nat} {G : HostSubgraph k n}
    {A : Vertex k n → Prop} {X Y : List (Vertex k n)}
    (coverX : ∀ x∈X, A x) (coverY : ∀ x∈Y, A x)
    (Xnd : X.Nodup) (large : 5≤X.length) (yNonempty : ∃ y, y∈Y)
    (degreeLow : ∀ y∈Y, ∃ a b, NeighborPair (Induced G.adj A) y a b)
    (degreeHigh : ∀ x∈X, ∃ a b c, Induced G.adj A x a ∧ Induced G.adj A x b ∧
      Induced G.adj A x c ∧ a≠b ∧ a≠c ∧ b≠c ∧ (a∈X∨a∈Y) ∧ (b∈X∨b∈Y) ∧ (c∈X∨c∈Y)) :
    ∃ x∈X, ∃ y∈Y, x.1≠y.1 ∧ ¬G.adj x y := by
  have sym : ∀ {x y}, Induced G.adj A x y → Induced G.adj A y x :=
    fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  obtain ⟨x,xm,y,ym,ne,miss⟩ :=
    high_low_allowed_nonedge (B:=Induced G.adj A) (fun e => sym e) (fun e => e.1) Xnd large yNonempty degreeLow degreeHigh
  exact ⟨x,xm,y,ym,ne,fun e => miss ⟨e,coverX _ xm,coverY _ ym⟩⟩

#print axioms high_low_allowed_in_block
end LowerPath
end LongCyclePartite