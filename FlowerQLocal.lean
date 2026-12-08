import FlowerPShapes
import FlowerQAll

namespace LongCyclePartite.FlowerBase
open FlowerCertificates (adjacent edgeKey markedEdge on legalOne q_scaled_path q_finite_coverage qM qOld qEdge expectedQ qPairKey testQ expected expected_contains)

def touches (j k : Nat) (v : Fin 4) (e : Fin 6) : Prop :=
  if e.val<3 then j=k ∧ (v.val=0 ∨ v.val=e.val+1)
  else (j=k ∨ j=k+1) ∧ v.val=e.val-2

instance touchesDec (j k : Nat) (v : Fin 4) (e : Fin 6) : Decidable (touches j k v e) := by
  unfold touches
  infer_instance

theorem on_local_touches {m j k : Nat} (h : k+1<m) (v : Fin 4) (e : Fin 6) :
    on (4*j+v.val) (markedEdge m k e.val)=true ↔ touches j k v e := by
  have E := e.isLt
  have V := v.isLt
  have C : ¬k+1=m := by omega
  by_cases sp : e.val<3
  · have a : ∀ t : Nat, t<4 → (4*j+v.val=4*k+t ↔ j=k ∧ v.val=t) := by
      intro t tm
      constructor
      · intro he; constructor <;> omega
      · rintro ⟨rfl,rfl⟩; rfl
    have e₁ : 4*j+v.val=4*k ↔ j=k ∧ v.val=0 := by simpa using a 0 (by decide)
    have e₂ := a (e.val+1) (by omega)
    simp only [markedEdge,sp,if_true,on_edge_values,touches]
    have rr : 4*k+1+e.val=4*k+(e.val+1) := by omega
    rw [rr,e₁,e₂]
    exact ⟨fun z => z.elim (fun t => ⟨t.1,Or.inl t.2⟩) (fun t => ⟨t.1,Or.inr t.2⟩),
      fun z => z.2.elim (fun t => Or.inl ⟨z.1,t⟩) (fun t => Or.inr ⟨z.1,t⟩)⟩
  · have a : ∀ q : Nat, 4*j+v.val=4*q+1+(e.val-3) ↔ j=q ∧ v.val=e.val-2 := by
      intro q
      constructor
      · intro he; constructor <;> omega
      · intro he; obtain ⟨x,y⟩ := he; omega
    simp only [markedEdge,sp,if_false,C,Nat.mod_eq_of_lt h,on_edge_values,touches,a]
    exact ⟨fun z => z.elim (fun t => ⟨Or.inl t.1,t.2⟩) (fun t => ⟨Or.inr t.1,t.2⟩),
      fun z => z.1.elim (fun t => Or.inl ⟨t,z.2⟩) (fun t => Or.inr ⟨t,z.2⟩)⟩

theorem local_point_mem_edge {m j k : Nat} (hj : j<m) (hk : k+1<m) (v : Fin 4) (e : Fin 6) :
    cell j v.val hj v.isLt∈localEnds hk (.edge e) ↔ touches j k v e := by
  let I := codeEdge (m:=m) k e.val (by omega) e.isLt
  have orig := on_local_touches hk (j:=j) v e
  rw [←code_edge_key (by omega : k<m) e,on_edge_values] at orig
  change (4*j+v.val=(endpointMap I).1.val ∨ 4*j+v.val=(endpointMap I).2.val ↔ _) at orig
  constructor
  · intro hm
    change cell j v.val hj v.isLt∈[(endpointMap I).1,(endpointMap I).2] at hm
    rcases (by simpa using hm : cell j v.val hj v.isLt=(endpointMap I).1 ∨ cell j v.val hj v.isLt=(endpointMap I).2) with b|b
    · exact orig.mp (Or.inl ((congrArg Fin.val b)))
    · exact orig.mp (Or.inr ((congrArg Fin.val b)))
  · intro hm
    change cell j v.val hj v.isLt∈[(endpointMap I).1,(endpointMap I).2]
    rcases orig.mpr hm with u|u
    · have eq : cell j v.val hj v.isLt=(endpointMap I).1 := Fin.ext u
      simp [eq]
    · have eq : cell j v.val hj v.isLt=(endpointMap I).2 := Fin.ext u
      simp [eq]

theorem finite_q_local {m j k : Nat} (hm : 5≤m) (hv : j+1<m) (he : k+1<m)
    (v : Fin 4) (e : Fin 6) {p : List Nat}
    (raw : ∃ a t : Nat, p.Nodup ∧ p.head?=some a ∧ p.getLast?=some t ∧
      4*m-(if on (4*j+v.val) (markedEdge m k e.val) then 1 else 0)≤p.length ∧
      (∀ u∈p,u<4*m) ∧ chain (fun u v => legalOne m (markedEdge m k e.val) u v=true) p ∧
      ((a=4*j+v.val ∧ on t (markedEdge m k e.val)=true) ∨ (t=4*j+v.val ∧ on a (markedEdge m k e.val)=true))) :
    localWitness hv he (.point v) (.edge e) (if touches j k v e then 1 else 0) := by
  obtain ⟨a,t,nd,h,l,d,all,law,ends⟩ := raw
  let L := localForbid he (.edge e)
  have f : ∀ z∈L, edgeKey z.1.val z.2.val=markedEdge m k e.val := by
    intro z zm
    change z∈[endpointMap (codeEdge k e.val (by omega) e.isLt)] at zm
    have e₀ := List.mem_singleton.mp zm
    subst z
    exact code_edge_key (by omega) e
  have amount : (if on (4*j+v.val) (markedEdge m k e.val) then 1 else 0) =
      (if touches j k v e then 1 else 0 : Nat) := by
    by_cases q : touches j k v e
    · simp [q,(on_local_touches he v e).mpr q]
    · have b : on (4*j+v.val) (markedEdge m k e.val)=false :=
        Bool.eq_false_iff.mpr (fun z => q ((on_local_touches he v e).mp z))
      simp [q,b]
  rw [amount] at d
  have new := raw_certificate_path hm L nd h l d all (chain_mono (fun {a b} step => by
    have e₀ : adjacent m a b=true ∧ edgeKey a b≠markedEdge m k e.val := by simpa [legalOne] using step
    exact ⟨e₀.1,fun z zm => by rw [f z zm]; exact e₀.2⟩) _ law)
  have pt : toOld hm (4*j+v.val) = cell j v.val (by omega : j<m) v.isLt := by
    have t := v.isLt
    exact Fin.ext (toOld_val hm (by omega))
  rcases ends with ⟨ha,ht⟩|⟨ht,ha⟩
  · rw [ha,pt] at new
    exact ⟨_,by simp [localEnds],_,on_local_edge hm he e ht,new⟩
  · rw [ht,pt] at new
    exact ⟨_,by simp [localEnds],_,on_local_edge hm he e ha,marked_path_reverse new⟩

theorem q_local_swap {m j k d : Nat} {hj : j+1<m} {hk : k+1<m} (v : Fin 4) (e : Fin 6)
    (h : localWitness hj hk (.point v) (.edge e) d) : localWitness hk hj (.edge e) (.point v) d := by
  obtain ⟨a,ma,b,mb,p⟩ := h
  have eq : localForbid hj (.point v)++localForbid hk (.edge e) =
      localForbid hk (.edge e)++localForbid hj (.point v) := by simp [localForbid]
  rw [eq] at p
  exact ⟨b,mb,a,ma,marked_path_reverse p⟩

#print axioms finite_q_local
end LongCyclePartite.FlowerBase
