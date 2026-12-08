import LowerDense

namespace LongCyclePartite
namespace LowerPath

noncomputable def lowList {k n : Nat} (G : HostSubgraph k n)
    (A : Vertex k n → Prop) (vs : List (Vertex k n)) : List (Vertex k n) := by
  classical
  exact (insideList vs A).filter (fun x => decide (LowAt (Induced G.adj A) x))

noncomputable def doubleEdges {k n : Nat} (G : HostSubgraph k n)
    (A : Vertex k n → Prop) (es : List (Vertex k n × Vertex k n)) :
    List (Vertex k n × Vertex k n) := by
  classical
  exact (edgeInsideList es A).filter (fun e => decide
    (LowAt (Induced G.adj A) e.1 ∧ LowAt (Induced G.adj A) e.2))

theorem double_mem {k n : Nat} {G : HostSubgraph k n}
    {A : Vertex k n → Prop} {es : List (Vertex k n × Vertex k n)} {x y : Vertex k n} :
    (x,y)∈doubleEdges G A es ↔ (x,y)∈es ∧ A x ∧ A y ∧
      LowAt (Induced G.adj A) x ∧ LowAt (Induced G.adj A) y := by
  classical
  simp [doubleEdges,edge_inside_mem,and_assoc]

def EdgeEq {V : Type} (x y : V) (e : V×V) : Prop :=
  (x=e.1 ∧ y=e.2) ∨ (x=e.2 ∧ y=e.1)

theorem index_of_mem {V : Type} {D : List V} {e : V} (em : e∈D) :
    ∃ i : Fin D.length, D[i.val]=e := by
  induction D with
  | nil => cases em
  | cons a t ih =>
    rcases List.mem_cons.mp em with rfl|q
    · exact ⟨⟨0,by simp⟩,rfl⟩
    · obtain ⟨i,eq⟩ := ih q
      exact ⟨⟨i.val+1,by simp⟩,eq⟩

noncomputable def doubleTag {V : Type} (D : List (V×V)) (x y : V) :
    Option (Fin D.length) := by
  classical
  exact if h : ∃ i : Fin D.length, EdgeEq x y D[i.val] then
    some (Classical.choose h) else none

theorem doubleTag_some {V : Type} {D : List (V×V)} {x y : V} {i : Fin D.length}
    (eq : doubleTag D x y = some i) : EdgeEq x y D[i.val] := by
  classical
  by_cases h : ∃ j : Fin D.length, EdgeEq x y D[j.val]
  · have g : Classical.choose h = i := by simpa [doubleTag,h] using eq
    rw [←g]
    exact Classical.choose_spec h
  · simp [doubleTag,h] at eq

theorem doubleTag_unique_pair {V : Type} {D : List (V×V)}
    {a b x y : V} {i : Fin D.length}
    (h : doubleTag D a b = some i) (g : doubleTag D x y = some i) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  rcases doubleTag_some h with ⟨a₁,b₁⟩|⟨a₁,b₁⟩ <;>
    rcases doubleTag_some g with ⟨x₁,y₁⟩|⟨x₁,y₁⟩
  · exact Or.inl ⟨a₁.trans x₁.symm,b₁.trans y₁.symm⟩
  · exact Or.inr ⟨a₁.trans y₁.symm,b₁.trans x₁.symm⟩
  · exact Or.inr ⟨a₁.trans y₁.symm,b₁.trans x₁.symm⟩
  · exact Or.inl ⟨a₁.trans x₁.symm,b₁.trans y₁.symm⟩

theorem doubleTag_cover_edge {k n : Nat} {G : HostSubgraph k n}
    {A : Vertex k n → Prop} {es : List (Vertex k n × Vertex k n)}
    (exactE : ExactEdges G es)
    {x y : Vertex k n} (e : Induced G.adj A x y) :
    1 ≤ highBit (blockHigh (Induced G.adj A)) x+
        highBit (blockHigh (Induced G.adj A)) y+
        labelBit (doubleTag (doubleEdges G A es)) x y := by
  classical
  by_cases hx : LowAt (Induced G.adj A) x <;> by_cases hy : LowAt (Induced G.adj A) y
  · have hm : (x,y)∈doubleEdges G A es ∨ (y,x)∈doubleEdges G A es := by
      rcases (exactE.2.2 _ _).mp e.1 with h|h
      · exact Or.inl (double_mem.mpr ⟨h,e.2.1,e.2.2,hx,hy⟩)
      · exact Or.inr (double_mem.mpr ⟨h,e.2.2,e.2.1,hy,hx⟩)
    have h : ∃ i : Fin (doubleEdges G A es).length, EdgeEq x y (doubleEdges G A es)[i.val] := by
      rcases hm with hm|hm
      · obtain ⟨i,j⟩ := index_of_mem hm
        exact ⟨i,by simp [EdgeEq,j]⟩
      · obtain ⟨i,j⟩ := index_of_mem hm
        exact ⟨i,by simp [EdgeEq,j]⟩
    simp [labelBit,doubleTag,h]
  · have hy' := (blockHigh_iff (R:=Induced G.adj A)).mpr hy
    simp [highBit,hy']; omega
  · have hx' := (blockHigh_iff (R:=Induced G.adj A)).mpr hx
    simp [highBit,hx']; omega
  · have hx' := (blockHigh_iff (R:=Induced G.adj A)).mpr hx
    simp [highBit,hx']; omega

theorem singleton_low_ends {V : Type} {R : V → V → Prop} {z : V}
    (lo : LowAt R z) (single : ∀ w, R z w → ¬LowAt R w) :
    ∃ a b, R z a ∧ R z b ∧ ¬LowAt R a ∧ ¬LowAt R b ∧ NeighborPair R z a b := by
  obtain ⟨a,b,ea,eb,pair⟩ := lo
  exact ⟨a,b,ea,eb,single _ ea,single _ eb,pair⟩

#print axioms doubleTag_unique_pair
#print axioms doubleTag_cover_edge
end LowerPath
end LongCyclePartite