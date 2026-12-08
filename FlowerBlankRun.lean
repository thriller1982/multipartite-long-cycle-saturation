import FlowerCleanExtend
import IndexPaths

namespace LongCyclePartite.FlowerBase

theorem one_complete_of_two_columns {m u v : Nat} (uv : u≠v)
    {p : List (Fin (4*m))} (nd : p.Nodup) (near : 4*m-1≤p.length) :
    (∀ x : Fin (4*m), x.val/4=u → x∈p) ∨ (∀ x : Fin (4*m), x.val/4=v → x∈p) := by
  classical
  by_cases a : ∀ x : Fin (4*m), x.val/4=u → x∈p
  · exact Or.inl a
  by_cases b : ∀ x : Fin (4*m), x.val/4=v → x∈p
  · exact Or.inr b
  have absent (g : Nat) (f : ¬∀ x : Fin (4*m), x.val/4=g → x∈p) :
      ∃ x : Fin (4*m), x.val/4=g ∧ x∉p := by
    by_cases ok : ∃ x : Fin (4*m), x.val/4=g ∧ x∉p
    · exact ok
    · exact False.elim (f (fun x xg => Classical.byContradiction (fun n => ok ⟨x,xg,n⟩)))
  obtain ⟨x,xc,xn⟩ := absent u a
  obtain ⟨y,yc,yn⟩ := absent v b
  exfalso
  have xy : x≠y := fun e => uv (xc.symm.trans (e ▸ yc))
  exact InsertPath.not_two_omissions nd (Alternating.enum_nodup (4*m))
    (fun z _ => Alternating.enum_mem z) (by simp; omega)
    (Alternating.enum_mem x) (Alternating.enum_mem y) xy xn yn

theorem extend_in_blank_run {m j : Nat} (hm : 5≤m) (interior : j+3<m)
    {p : List (Fin (4*m))} {a b : Fin (4*m)} {marks : List (Fin (4*m)×Fin (4*m))}
    (nd : p.Nodup) (c : chain (fun x y => modelAdj m x y ∧ avoidPairs marks x y) p)
    (h : p.head?=some a) (t : p.getLast?=some b) (near : 4*m-1≤p.length)
    (aClear : a.val/4≠j+1 ∧ a.val/4≠j+2) (bClear : b.val/4≠j+1 ∧ b.val/4≠j+2) :
    ∃ g : Nat, j≤g ∧ g≤j+2 ∧ g+1<m ∧
      longPath (fun x y => modelAdj (m+4) x y ∧ avoidPairs (mappedPairs (shiftPoint g) marks) x y)
        (p.length+16) (shiftPoint g a) (shiftPoint g b) := by
  rcases one_complete_of_two_columns (u:=j+1) (v:=j+2) (by omega) nd near with l|r
  · have full : ∀ x : Fin (4*m), x.val/4=j+1 → x∈p ∧ x≠a ∧ x≠b :=
      fun x xj => ⟨l x xj,fun e => aClear.1 (e ▸ xj),fun e => bClear.1 (e ▸ xj)⟩
    obtain ⟨g,bounds,hg,path⟩ := extend_at_complete_column hm (j:=j+1) (by omega) (by omega) nd c h t full
    exact ⟨g,by rcases bounds with b|b <;> omega,by rcases bounds with b|b <;> omega,hg,path⟩
  · have full : ∀ x : Fin (4*m), x.val/4=j+2 → x∈p ∧ x≠a ∧ x≠b :=
      fun x xj => ⟨r x xj,fun e => aClear.2 (e ▸ xj),fun e => bClear.2 (e ▸ xj)⟩
    obtain ⟨g,bounds,hg,path⟩ := extend_at_complete_column hm (j:=j+2) (by omega) (by omega) nd c h t full
    exact ⟨g,by rcases bounds with b|b <;> omega,by rcases bounds with b|b <;> omega,hg,path⟩

#print axioms extend_in_blank_run
end LongCyclePartite.FlowerBase
