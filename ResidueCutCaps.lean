import ResidueCutNoLong
import PetersenNoHamilton
import FlowerEvenExact

namespace LongCyclePartite.ResidueThreeCut

variable {V : Type}
theorem side_map_nodup {n : Nat} {f : V→Bool} {side : Bool}
    {g : V→Fin n} (inj : ∀ {x y}, f x=side → f y=side → g x=g y → x=y)
    {l : List V} (nL : l.Nodup) (col : allColor f side l) : (l.map g).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nL
  intro x y xm ym ne eq
  exact ne (inj (col x xm) (col y ym) eq)

theorem side_bound_from_parent {n : Nat} {f : V→Bool} {side : Bool}
    {g : V→Fin n} (inj : ∀ {x y}, f x=side → f y=side → g x=g y → x=y)
    {gone : Fin n} (avoid : ∀ {x}, f x=side → g x≠gone)
    {l : List V} (nL : l.Nodup) (col : allColor f side l) : l.length≤n-1 := by
  have nd := side_map_nodup @inj nL col
  have bound := LowerPath.sub_length_left_nodup nd
    (r:=(Alternating.enum n).erase gone) (fun {y} ym => by
      obtain ⟨x,xm,rfl⟩ := List.mem_map.mp ym
      exact (List.mem_erase_of_ne (avoid (col x xm))).mpr (Alternating.enum_mem _))
  rw [List.length_map,List.length_erase_of_mem (Alternating.enum_mem gone),Alternating.enum_length] at bound
  exact bound

theorem no_full_side_from_parent {n : Nat} (n3 : 3≤n) {R : V→V→Prop}
    {f : V→Bool} {side : Bool} {C : List (V×V)}
    {parent : Fin n→Fin n→Prop} {g : V→Fin n} {gone : Fin n}
    (inj : ∀ {x y}, f x=side → f y=side → g x=g y → x=y)
    (avoid : ∀ {x}, f x=side → g x≠gone)
    (pres : ∀ {x y}, R x y → f x=side → f y=side → parent (g x) (g y))
    (port : ∀ {x y}, (if side then (x,y) else (y,x))∈C → parent gone (g x) ∧ parent (g x) gone)
    (bad : ¬longCycle parent n) : FullSideImpossible R f C side (n-1) := by
  intro x y xin yin l nd ch h t col lo
  obtain ⟨u,um⟩ := xin
  obtain ⟨v,vm⟩ := yin
  let w := l.map g
  have head : w.head?=some (g x) := by simp [w,List.head?_map,h]
  have last : w.getLast?=some (g y) := by simp [w,List.getLast?_map,t]
  have pn : w.Nodup := side_map_nodup @inj nd col
  have c : chain parent w := by
    have cc := LowerPath.chain_induced l ch col
    exact chain_map g (fun e => pres e.1 e.2.1 e.2.2) l cc
  have fresh : gone∉w := by
    intro m
    obtain ⟨a,am,ag⟩ := List.mem_map.mp m
    exact avoid (col a am) ag
  have length : n≤(gone::w).length := by simp [w]; omega
  exact bad ⟨gone::w,gone,g y,List.nodup_cons.mpr ⟨fresh,pn⟩,
    chain_prepend c head (port um).1,rfl,by rw [List.getLast?_cons,last]; rfl,
    (port vm).2,length,by omega⟩

#print axioms side_bound_from_parent
#print axioms no_full_side_from_parent
end LongCyclePartite.ResidueThreeCut




