import LowerBridges

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem cut_comm {x y u v : V} : CutEdge R x y u v ↔ CutEdge R y x u v := by
  exact and_congr_right (fun _ => and_comm)

theorem walk_avoid_cut_left {x y a b : V}
    (h : WalkOn R (fun v => v≠x) a b) :
    WalkOn (CutEdge R x y) (fun _ => True) a b := by
  obtain ⟨l,c,f,e,all⟩ := h
  exact ⟨l,chain_avoids_edge l c (fun hm => all x hm rfl),f,e,fun _ _ => trivial⟩

theorem walk_avoid_cut_right {x y a b : V}
    (h : WalkOn R (fun v => v≠y) a b) :
    WalkOn (CutEdge R x y) (fun _ => True) a b := by
  obtain ⟨l,c,f,e,all⟩ := walk_avoid_cut_left (x:=y) (y:=x) h
  exact ⟨l,chain_mono (fun e => cut_comm.mp e) l c,f,e,all⟩

theorem robust_three_nonbridge {ok : V → Prop} (rob : Robust R ok)
    {x y z : V} (xo : ok x) (yo : ok y) (zo : ok z)
    (xy : x≠y) (zx : z≠x) (zy : z≠y) : ¬Bridge R x y := by
  intro be
  have a := walk_mono (rob y x z xo zo xy zy) (fun _ h => h.2)
  have b := walk_mono (rob x z y zo yo zx xy.symm) (fun _ h => h.2)
  exact be.2 (walk_trans (walk_avoid_cut_right a) (walk_avoid_cut_left b))

theorem cycle_for_nonbridge {x y : V}
    (xe : R x y) (xy : x≠y) (nb : ¬Bridge R x y) :
    ∃ (l : List V) (z : V),
      l.Nodup ∧ chain R l ∧ l.head? = some x ∧ l.getLast? = some y ∧
      z∈l ∧ z≠x ∧ z≠y ∧ 3≤l.length := by
  have w : WalkOn (CutEdge R x y) (fun _ => True) x y := by
    exact Classical.byContradiction (fun h => nb ⟨xe,h⟩)
  obtain ⟨l,nd,ch,hs,he,_⟩ := walk_has_simple_path w
  have old := chain_mono (fun e => e.1) l ch
  cases l with
  | nil => cases hs
  | cons a r =>
    simp at hs
    subst a
    cases r with
    | nil =>
      have eq : x=y := Option.some.inj he
      exact False.elim (xy eq)
    | cons z r =>
      have zx : z≠x := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      have zy : z≠y := fun e => ch.1.2.1 ⟨rfl,e⟩
      cases r with
      | nil =>
        have e : z=y := Option.some.inj he
        exact False.elim (zy e)
      | cons q r =>
        exact ⟨x::z::q::r,z,nd,old,rfl,he,by simp,zx,zy,by simp⟩

theorem nonbridge_has_maximal_block [BEq V] [LawfulBEq V]
    {vs : List V} (nd : vs.Nodup) (all : ∀ x, x∈vs)
    (sym : ∀ {a b}, R a b → R b a) {x y : V} (e : R x y) (xy : x≠y) (nb : ¬Bridge R x y) :
    ∃ B, MaximalRobust R B ∧ B x ∧ B y ∧ ∃ z, B z ∧ z≠x ∧ z≠y := by
  obtain ⟨l,z,n,c,f,g,zm,zx,zy,_⟩ := cycle_for_nonbridge (R:=R) e xy nb
  have r := cycle_vertices_robust (R:=R) (fun h => sym h) n c f g (sym e)
  obtain ⟨B,h,inc⟩ := exists_maximal_robust nd all r
  exact ⟨B,h,inc x (mem_first f),inc y (getLast_mem g),z,inc z zm,zx,zy⟩

#print axioms robust_three_nonbridge
#print axioms nonbridge_has_maximal_block
end LowerPath
end LongCyclePartite