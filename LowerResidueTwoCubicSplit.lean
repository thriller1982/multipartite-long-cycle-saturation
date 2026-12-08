import LowerResidueTwoFinalTwo

namespace LongCyclePartite
namespace LowerPath

section OneCross
variable {V W : Type} {R : V→V→Prop} (hi : V→Bool) (color : V→W)
    (changeCost : ∀ {x y}, R x y → color x≠color y → (hi x && hi y)=true)
include changeCost

theorem zero_change_colors {x : V} {p : List V} (ch : chain R (x::p))
    (cost : countDirect hi (x::p)=0) :
    ∀ z∈x::p,color z=color x := by
  induction p generalizing x with
  | nil => intro z zm; simpa using congrArg color (List.mem_singleton.mp zm)
  | cons a t ih =>
    simp only [countDirect] at cost
    have eq : color x=color a := by
      apply Classical.byContradiction
      intro ne
      have c := changeCost ch.1 ne
      have one : (if (hi x && hi a)=true then (1:Nat) else 0)=1 := if_pos c
      have k : (if (hi x && hi a)=true then (1:Nat) else 0)+countDirect hi (a::t)=0 := cost
      rw [one] at k
      omega
    have ct : countDirect hi (a::t)=0 := by omega
    intro w wm
    rcases List.mem_cons.mp wm with rfl|m
    · rfl
    · exact (ih ch.2 ct w m).trans eq.symm

theorem one_change_colors {x y : V} {p : List V} (ch : chain R (x::p))
    (endp : (x::p).getLast?=some y) (cost : countDirect hi (x::p)≤1) :
    ∀ z∈x::p,color z=color x ∨ color z=color y := by
  induction p generalizing x y with
  | nil => intro z zm; exact Or.inl (congrArg color (List.mem_singleton.mp zm))
  | cons a t ih =>
    simp only [countDirect] at cost
    have ea : (a::t).getLast?=some y := by simpa using endp
    have rest : countDirect hi (a::t)≤1 := by omega
    intro w wm
    rcases List.mem_cons.mp wm with rfl|m
    · exact Or.inl rfl
    by_cases eq : color x=color a
    · exact (ih ch.2 ea rest w m).imp (fun e => e.trans eq.symm) id
    · have c := changeCost ch.1 eq
      have one : (if (hi x && hi a)=true then (1:Nat) else 0)=1 := if_pos c
      have k : (if (hi x && hi a)=true then (1:Nat) else 0)+countDirect hi (a::t)≤1 := cost
      rw [one] at k
      have z : countDirect hi (a::t)=0 := by omega
      have h := zero_change_colors hi color @changeCost ch.2 z
      exact Or.inr ((h w m).trans (h y (getLast_mem ea)).symm)
end OneCross

theorem no_mixed_old_two_chain_same {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 4≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    (nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v →
      Induced G.adj A u v → LowAt (Induced G.adj A) z →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False)
    {a z b : CoreV k n} (az : Induced G.adj A a z) (zb : Induced G.adj A z b)
    (ah : coreHigh G A a=true) (bh : coreHigh G A b=true)
    (zl : coreHigh G A z=false) : a.1=b.1 := by
  by_cases ab : a=b
  · exact congrArg Prod.fst ab
  · have za : z≠a := fun h => Bool.noConfusion (ah.symm.trans (h ▸ zl))
    exact no_mixed_via_same_color sat el bm @nomix ah bh ⟨⟨z,zl,za,az,zb⟩,ab⟩

theorem residue_cubic_old_two_colors {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (el : 18≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (CoreV k n)} (vn : vs.Nodup) (all : ∀ x,x∈vs)
    {es : List (CoreV k n×CoreV k n)} (ex : ExactEdges G es) (empty : doubleEdges G A es=[])
    (tight : 2*(highListOf G A vs).length=ell+2) (big : 5≤(insideList vs A).length)
    (nomix : ∀ {u z v}, Induced G.adj A u z → Induced G.adj A z v →
      Induced G.adj A u v → LowAt (Induced G.adj A) z →
      ¬LowAt (Induced G.adj A) u → ¬LowAt (Induced G.adj A) v → False)
    {x y : CoreV k n} (xm : x∈highListOf G A vs) (ym : y∈highListOf G A vs)
    (xy : x.1≠y.1) (miss : ¬G.adj x y) :
    ∀ w∈highListOf G A vs,w.1=x.1 ∨ w.1=y.1 := by
  classical
  let X := highListOf G A vs
  let B := Induced G.adj A
  let f := coreHigh G A
  have sym : ∀ {a b}, B a b → B b a := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  have edgeLow {u z : CoreV k n} (uz : B u z) (zl : LowAt B z) : f u=true := by
    cases hu : f u
    · exact False.elim (no_edge_between_lows ex empty uz ((coreLow_iff uz.2.1).mp hu) zl)
    · rfl
  have low_pick (z : CoreV k n) (lo : LowAt B z) : ∃ a,B z a := by
    obtain ⟨a,b,za,zb,p⟩ := lo
    exact ⟨a,za⟩
  let paint := fun z : CoreV k n => if lo : LowAt B z then (Classical.choose (low_pick z lo)).1 else z.1
  have paint_hi {z} (zf : f z=true) : paint z=z.1 := by
    have no := (coreHigh_iff.mp zf).2
    simp [paint,no]
  have paint_mate {u z} (e : B u z) (lo : LowAt B z) : paint u=paint z := by
    have uf := edgeLow e lo
    have mate : B z (Classical.choose (low_pick z lo)) := Classical.choose_spec (low_pick z lo)
    have mf := edgeLow (sym mate) lo
    have eq := no_mixed_old_two_chain_same sat (by omega) bm @nomix e mate uf mf
      ((coreLow_iff e.2.2).mpr lo)
    rw [paint_hi uf]
    simpa [paint,lo] using eq
  have change {u v} (e : B u v) (diff : paint u≠paint v) : (f u && f v)=true := by
    cases ul : f u
    · exact False.elim (diff (paint_mate (sym e) ((coreLow_iff e.2.1).mp ul)).symm)
    · cases vl : f v
      · exact False.elim (diff (paint_mate e ((coreLow_iff e.2.2).mp vl)))
      · rfl
  have lim : 2*X.length+(doubleEdges G A es).length≤ell+2 := by
    simpa [X,empty] using Nat.le_of_eq tight
  obtain ⟨p,pn,pc,ph,pt,_,budget,full,_⟩ :=
    actual_project_old_ends sat (by omega) bm vn all big ex lim xm ym xy miss
  have bd : countDirect f p≤1 := by
    change countDirect f p+ell+1≤2*X.length+(doubleEdges G A es).length at budget
    omega
  intro w wm
  have wf := coreHigh_iff.mpr (mem_high_list.mp wm).2
  have xf := coreHigh_iff.mpr (mem_high_list.mp xm).2
  have yf := coreHigh_iff.mpr (mem_high_list.mp ym).2
  have visit := (List.mem_filter.mp (full w wm)).1
  have colorW : paint w=paint x ∨ paint w=paint y := by
    cases p with
    | nil => cases ph
    | cons a t =>
      have ax : a=x := Option.some.inj ph
      subst a
      exact one_change_colors f paint @change pc pt bd w visit
  simpa [paint_hi wf,paint_hi xf,paint_hi yf] using colorW

#print axioms zero_change_colors
#print axioms one_change_colors
#print axioms no_mixed_old_two_chain_same
#print axioms residue_cubic_old_two_colors
end LowerPath
end LongCyclePartite




