import FlowerCompact
import FlowerCertAll

namespace LongCyclePartite.FlowerBase
open FlowerCertificates (adjacent edgeKey markedEdge on legal scaled_path finite_coverage mOf)

theorem avoid_symm {V : Type} {L : List (V×V)} {x y : V} (h : avoidPairs L x y) :
    avoidPairs L y x := by
  intro e m z
  exact h e m (z.elim (fun a => Or.inr ⟨a.2,a.1⟩) (fun a => Or.inl ⟨a.2,a.1⟩))

theorem marked_path_reverse {m d : Nat} {L : List (Fin (4*m)×Fin (4*m))} {x y : Fin (4*m)}
    (p : longPath (fun a b => modelAdj m a b ∧ avoidPairs L a b) d x y) :
    longPath (fun a b => modelAdj m a b ∧ avoidPairs L a b) d y x :=
  path_reverse (fun e => ⟨adjacent_model_symm e.1,avoid_symm e.2⟩) p

theorem on_edge_values (n a b : Nat) :
    on n (edgeKey a b)=true ↔ n=a ∨ n=b := by
  by_cases order : a<b <;> simp [on,edgeKey,order,or_comm]

theorem on_local_edge {m j u : Nat} (hm : 5≤m) (hj : j+1<m) (A : Fin 6)
    (e : on u (markedEdge m j A.val)=true) :
    toOld hm u∈localEnds hj (.edge A) := by
  let i := codeEdge (m:=m) j A.val (by omega) A.isLt
  have key : edgeKey (endpointMap i).1.val (endpointMap i).2.val = markedEdge m j A.val := by
    simpa [i,code_column,code_kind] using marked_ends_exact i
  rw [←key,on_edge_values] at e
  have to_val (x : Fin (4*m)) : toOld hm x.val=x := Fin.ext (toOld_val hm x.isLt)
  unfold localEnds
  change toOld hm u∈[(endpointMap i).1,(endpointMap i).2]
  rcases e with e|e
  · rw [e,to_val]; simp
  · rw [e,to_val]; simp

theorem raw_certificate_path {m d x y : Nat} (hm : 5≤m)
    (L : List (Fin (4*m)×Fin (4*m))) {p : List Nat} (nd : p.Nodup)
    (h : p.head?=some x) (t : p.getLast?=some y) (dlo : d≤p.length)
    (bounded : ∀ a∈p,a<4*m)
    (c : chain (fun a b => adjacent m a b=true ∧
      ∀ e∈L,edgeKey a b≠edgeKey e.1.val e.2.val) p) :
    longPath (fun a b => modelAdj m a b ∧ avoidPairs L a b) d (toOld hm x) (toOld hm y) := by
  have pn : (p.map (toOld hm)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y xm ym ne eq
    exact ne ((toOld_val hm (bounded x xm)).symm.trans ((congrArg Fin.val eq).trans (toOld_val hm (bounded y ym))))
  have ch {p : List Nat}
      (bd : ∀ a∈p,a<4*m)
      (c : chain (fun a b => adjacent m a b=true ∧ ∀ e∈L,edgeKey a b≠edgeKey e.1.val e.2.val) p) :
      chain (fun a b => modelAdj m a b ∧ avoidPairs L a b) (p.map (toOld hm)) := by
    induction p with
    | nil => trivial
    | cons a t ih =>
      cases t with
      | nil => trivial
      | cons b t =>
        have aV := toOld_val hm (bd a (by simp))
        have bV := toOld_val hm (bd b (by simp))
        refine ⟨⟨by simpa only [modelAdj,aV,bV] using c.1.1,?_⟩,?_⟩
        · intro e em yes
          apply c.1.2 e em
          rcases yes with ⟨af,bf⟩|⟨af,bf⟩
          · have x := congrArg Fin.val af
            have y := congrArg Fin.val bf
            rw [aV] at x
            rw [bV] at y
            rw [x,y]
          · have x := congrArg Fin.val af
            have y := congrArg Fin.val bf
            rw [aV] at x
            rw [bV] at y
            rw [x,y,edgeKey_symm]
        · exact ih (fun x m => bd x (List.mem_cons_of_mem _ m)) c.2
  exact ⟨p.map (toOld hm),pn,ch bounded c,by simp [List.head?_map,h],by simp [List.getLast?_map,t],by simpa⟩

theorem code_edge_key {m j : Nat} (h : j<m) (A : Fin 6) :
    let E := endpointMap (codeEdge j A.val h A.isLt)
    edgeKey E.1.val E.2.val=markedEdge m j A.val := by
  have e := marked_ends_exact (codeEdge j A.val h A.isLt)
  rw [code_column h A.isLt,code_kind h A.isLt] at e
  exact e

theorem finite_p_shape (s : Bool) (g c : Nat) (ok : goodShape s g c) (eg fg : Fin 6)
    (lt : s=true → eg.val<fg.val) (g7 : g≤7) (c7 : c≤7) :
    shapeWitness s g c ok (.edge eg) (.edge fg) 1 := by
  have adm : if s then g=0 ∧ 3≤c ∧ c%2=1 else g≤7 ∧ g+c≥2 ∧ (g+c)%2=0 := by
    have m := ok.2.1
    have odd := ok.2.2.1
    cases s
    · simp [shapeSize] at m odd ⊢
      omega
    · have ge := ok.2.2.2 rfl
      simp [shapeSize,ge] at m odd ⊢
      omega
  obtain ⟨r,mg,tc,rt⟩ := finite_coverage s eg.val fg.val g c eg.isLt fg.isLt lt ⟨ok.1,c7⟩ adm
  have out := scaled_path rt
  have ss : mOf s r=shapeSize s g c := by simp [mOf,shapeSize,mg,tc]
  have kk : (if s then 1 else 2+r.middle)=shapeCol s g := by simp [shapeCol,mg]
  simp only [ss,kk] at out
  let m := shapeSize s g c
  let k := shapeCol s g
  let fi := shape_first_lt ok
  let se := shape_second_lt ok
  let E := localForbid fi (.edge eg)
  let F := localForbid se (.edge fg)
  have ec : ∀ z∈E, edgeKey z.1.val z.2.val=markedEdge m 1 eg.val := by
    intro z ze
    change z∈[endpointMap (codeEdge 1 eg.val (by have := fi; omega) eg.isLt)] at ze
    have e := List.mem_singleton.mp ze
    subst z
    exact code_edge_key (m:=m) (j:=1) (by have := fi; omega) eg
  have fc : ∀ z∈F, edgeKey z.1.val z.2.val=markedEdge m k fg.val := by
    intro z ze
    change z∈[endpointMap (codeEdge k fg.val (by have := se; omega) fg.isLt)] at ze
    have e := List.mem_singleton.mp ze
    subst z
    exact code_edge_key (m:=m) (j:=k) (by have := se; omega) fg
  obtain ⟨x,y,n,h,t,d,b,path,ends⟩ := out
  have new := raw_certificate_path ok.2.1 (E++F) n h t d b (chain_mono (fun {a b} step => by
    have e : adjacent m a b=true ∧ edgeKey a b≠markedEdge m 1 eg.val ∧ edgeKey a b≠markedEdge m k fg.val := by
      simpa [legal,and_assoc] using step
    refine ⟨e.1,?_⟩
    intro z zm
    rcases List.mem_append.mp zm with f|f
    · rw [ec z f]; exact e.2.1
    · rw [fc z f]; exact e.2.2) _ path)
  rcases ends with ⟨e,f⟩|⟨f,e⟩
  · exact ⟨_,on_local_edge ok.2.1 fi eg e,_,on_local_edge ok.2.1 se fg f,new⟩
  · exact ⟨_,on_local_edge ok.2.1 fi eg e,_,on_local_edge ok.2.1 se fg f,marked_path_reverse new⟩

theorem normalized_p (s : Bool) (g c : Nat) (ok : goodShape s g c) (eg fg : Fin 6)
    (lt : s=true → eg.val<fg.val) : shapeWitness s g c ok (.edge eg) (.edge fg) 1 :=
  compact_reduction (.edge eg) (.edge fg) s (fun _ => 1) (fun _ => Nat.le_refl 1)
    (fun g c h sG sC => finite_p_shape s g c h eg fg lt sG sC) g c ok

#print axioms normalized_p
end LongCyclePartite.FlowerBase
