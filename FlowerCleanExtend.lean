import FlowerCutLanes

namespace LongCyclePartite.FlowerBase

private theorem lane_three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have n := i.isLt
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases h with e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Fin.ext e))

private theorem classify_wires (f : Fin 3→Bool)
    (openN : bit (f 0)+bit (f 1)+bit (f 2)=1 ∨ bit (f 0)+bit (f 1)+bit (f 2)=2) :
    (∃ a b d : Fin 3, a≠b ∧ a≠d ∧ b≠d ∧ ∀ i, f i=true ↔ i=a) ∨
    (∃ a b d : Fin 3, a≠b ∧ a≠d ∧ b≠d ∧ ∀ i, f i=true ↔ i=a ∨ i=b) := by
  cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2
  · simp [bit,h₀,h₁,h₂] at openN
  · apply Or.inl
    refine ⟨2,0,1,by decide,by decide,by decide,?_⟩
    intro i
    rcases lane_three i with rfl|rfl|rfl <;> simp [h₀,h₁,h₂]
  · apply Or.inl
    refine ⟨1,0,2,by decide,by decide,by decide,?_⟩
    intro i
    rcases lane_three i with rfl|rfl|rfl <;> simp [h₀,h₁,h₂]
  · apply Or.inr
    refine ⟨1,2,0,by decide,by decide,by decide,?_⟩
    intro i
    rcases lane_three i with rfl|rfl|rfl <;> simp [h₀,h₁,h₂]
  · apply Or.inl
    refine ⟨0,1,2,by decide,by decide,by decide,?_⟩
    intro i
    rcases lane_three i with rfl|rfl|rfl <;> simp [h₀,h₁,h₂]
  · apply Or.inr
    refine ⟨0,2,1,by decide,by decide,by decide,?_⟩
    intro i
    rcases lane_three i with rfl|rfl|rfl <;> simp [h₀,h₁,h₂]
  · apply Or.inr
    refine ⟨0,1,2,by decide,by decide,by decide,?_⟩
    intro i
    rcases lane_three i with rfl|rfl|rfl <;> simp [h₀,h₁,h₂]
  · simp [bit,h₀,h₁,h₂] at openN

theorem extend_on_usable_seam {m g : Nat} (hm : 5≤m) (hg : g+1<m)
    {p : List (Fin (4*m))} {a b : Fin (4*m)} {marks : List (Fin (4*m)×Fin (4*m))}
    (nd : p.Nodup) (c : chain (fun x y => modelAdj m x y ∧ avoidPairs marks x y) p)
    (h : p.head?=some a) (t : p.getLast?=some b)
    (oneTwo : useTotal p g hg=1 ∨ useTotal p g hg=2) :
    longPath (fun x y => modelAdj (m+4) x y ∧ avoidPairs (mappedPairs (shiftPoint g) marks) x y)
      (p.length+16) (shiftPoint g a) (shiftPoint g b) := by
  have cv := chain_mono (fun e => e.1) _ c
  have ch {T : Fin 3→Prop} (go : ∀ i, wireUse p g hg i=true → T i) :
      chain (fun x y => gapAllowed g T x y ∧ avoidPairs marks x y) p := by
    apply chain_from_steps
    intro e em
    have old := InsertPath.steps_chain c em
    exact ⟨⟨old.1,fun cross => go _ (wire_used_of_step hm hg cv em cross)⟩,old.2⟩
  have num (i : Fin 3) (z : wireUse p g hg i=true) : countLane g i p=1 := by
    rw [count_lane_eq_bit hm hg nd cv i,z]
    rfl
  rcases classify_wires (wireUse p g hg) oneTwo with ⟨u,v,w,uv,uw,vw,on⟩|⟨u,v,w,uv,uw,vw,on⟩
  · exact splice_single_sixteen hm hg uv uw vw nd (ch (fun i => (on i).mp))
      (num u ((on u).mpr rfl)) h t
  · exact splice_two_sixteen hm hg uv uw vw nd (ch (fun i => (on i).mp))
      (num u ((on u).mpr (Or.inl rfl))) (num v ((on v).mpr (Or.inr rfl))) h t

theorem extend_at_complete_column {m j : Nat} (hm : 5≤m) (pos : 0<j) (next : j+1<m)
    {p : List (Fin (4*m))} {a b : Fin (4*m)} {marks : List (Fin (4*m)×Fin (4*m))}
    (nd : p.Nodup) (c : chain (fun x y => modelAdj m x y ∧ avoidPairs marks x y) p)
    (h : p.head?=some a) (t : p.getLast?=some b)
    (full : ∀ x : Fin (4*m), x.val/4=j → x∈p ∧ x≠a ∧ x≠b) :
    ∃ g : Nat, (g=j-1 ∨ g=j) ∧ g+1<m ∧
      longPath (fun x y => modelAdj (m+4) x y ∧ avoidPairs (mappedPairs (shiftPoint g) marks) x y)
        (p.length+16) (shiftPoint g a) (shiftPoint g b) := by
  rcases ordinary_clean_usable pos next nd (chain_mono (fun e => e.1) _ c) h t full with use|use
  · exact ⟨j-1,Or.inl rfl,by omega,extend_on_usable_seam hm (by omega) nd c h t use⟩
  · exact ⟨j,Or.inr rfl,next,extend_on_usable_seam hm next nd c h t use⟩

#print axioms extend_on_usable_seam
#print axioms extend_at_complete_column
end LongCyclePartite.FlowerBase
