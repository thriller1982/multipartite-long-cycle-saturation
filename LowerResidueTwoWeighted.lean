import LowerResidueTwoReduce
import LowerEvenMain

namespace LongCyclePartite
namespace LowerPath

theorem weighted_route_balance {V : Type} {D : Nat} {R : V→V→Prop}
    {tag : V→V→Option (Fin D)} {hi : V→Bool}
    (loc : ∀ {x y}, R x y → 1 ≤ highBit hi x+highBit hi y+labelBit tag x y)
    {p : List V} {x y : V} (c : chain R (x::p)) (last : (x::p).getLast?=some y) :
    (x::p).length+highBit hi x+highBit hi y+countDirect hi (x::p) ≤
      2*((x::p).filter hi).length+1+(routeLabels tag (x::p)).length := by
  induction p generalizing x y with
  | nil =>
    simp at last
    subst y
    cases ex : hi x <;> simp [ex,highBit,countDirect,routeLabels]
  | cons a r ih =>
    have h := ih c.2 (by simpa using last)
    have lc := loc c.1
    simp only [high_cons_length,labels_cons_length,List.length_cons,countDirect] at h ⊢
    cases hx : hi x <;> cases ha : hi a <;> simp [highBit,hx,ha] at lc h ⊢ <;> omega

theorem degree_two_guest_impossible {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 18≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (has : HasThree A)
    {x a : CoreV k n} (out : ¬A x) (base : A a) (br : Bridge G.adj x a)
    (outside : ∀ t,A t → x.1≠t.1)
    {c d : Fin k} (colors : ∀ t,A t → t.1=c ∨ t.1=d)
    (even : ∃ q,ell=2*q) : False := by
  classical
  let B := Induced G.adj A
  let flag := fun t : CoreV k n => t.1==c
  have ir : ∀ {u v}, G.adj u v → u≠v := fun e h => G.partite e (congrArg Prod.fst h)
  obtain ⟨u,v,ua,va,au,av,uv⟩ := two_other_points has a
  obtain ⟨y,z,ya,za,ay,az,yz⟩ := at_least_two_neighbors bm.1 @ir base ua va au av uv
  obtain ⟨p,pn,pc,ph,pt,pl⟩ := bridge_contact_missing_path sat bm out base ya br
    (outside y ya) (ir ay).symm (by omega)
  have alt : ∀ {u v}, B u v → Alternates B flag u v := by
    intro u v edge
    have m := G.partite edge.1
    refine ⟨edge,?_⟩
    change (u.1==c) ≠ (v.1==c)
    intro eq
    rcases colors u edge.2.1 with uC|uD <;> rcases colors v edge.2.2 with vC|vD
    · exact m (uC.trans vC.symm)
    · have VC : v.1=c := by simpa [uC] using eq.symm
      exact m (uC.trans VC.symm)
    · have UC : u.1=c := by simpa [vC] using eq
      exact m (UC.trans vC.symm)
    · exact m (uD.trans vD.symm)
  have parity := alternating_even_count flag p (chain_mono @alt p pc) ph pt
    (alt (show B a y from ⟨ay,base,ya⟩)).2
  obtain ⟨q,eq⟩ := even
  have long : ell≤p.length := by omega
  have route := chain_mono (adj:=B) (adj':=G.adj) (fun b => b.1) p pc
  exact sat.1 ⟨p,a,y,pn,route,ph,pt,G.symmetric ay,long,by omega⟩

#print axioms weighted_route_balance
#print axioms degree_two_guest_impossible
end LowerPath
end LongCyclePartite
