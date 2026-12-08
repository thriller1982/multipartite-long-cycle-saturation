import LowerCut
import OddEdges

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem nested_detour_forbids_path [BEq V] [LawfulBEq V]
    {a b u z w v : V} {ell : Nat}
    (sym : ∀ {i j}, R i j → R j i)
    (large : 7 ≤ ell)
    (distinct : ([a,b,u,z,w,v] : List V).Nodup)
    (au : R a u) (uz : R u z) (zw : R z w) (wv : R w v) (vb : R v b)
    (boundary : ∀ {i j}, R i j → i ∈ ([a,b,u,z,w,v] : List V) →
      j ∉ ([a,b,u,z,w,v] : List V) → i=a ∨ i=b)
    (noLong : ¬longCycle R ell) (hw : longPath R ell a w) : False := by
  let region : List V := [a,b,u,z,w,v]
  obtain ⟨p,nd,ch,hs,he,len⟩ := hw
  by_cases has : ∃ x ∈ p, x ∉ region
  · obtain ⟨out,suf,f,outside,inside⟩ := detour_split sym boundary
      (show a∈region from by simp [region]) (show w∈region from by simp [region]) nd ch hs he has
    subst p
    have ndTail := (List.pairwise_append.mp nd).2.1
    have aNot : a ∉ b::suf := fun hm =>
      (List.nodup_cons.mp nd).1 (List.mem_append_right _ hm)
    have inc : ∀ {x}, x ∈ b::suf → x ∈ region.erase a := by
      intro x m
      have ne : x≠a := fun e => aNot (e ▸ m)
      apply ((distinct : region.Nodup).mem_erase_iff).mpr
      refine ⟨ne,?_⟩
      rcases List.mem_cons.mp m with rfl|e
      · simp [region]
      · exact inside x e
    have sizeTail := EdgeLists.subLength ndTail (distinct.erase a) @inc
    have era : (region.erase a).length=5 := by
      rw [List.length_erase_of_mem (show a∈region from by simp [region])]
      rfl
    rw [era] at sizeTail
    let l := (a::out)++[b]
    let back := [v,w,z,u]
    have ndL : l.Nodup := by
      have nd' : (l++suf).Nodup := by simpa [l,List.append_assoc] using nd
      exact (List.pairwise_append.mp nd').1
    have chL : chain R l := by
      have ch' : chain R (l++suf) := by simpa [l,List.append_assoc] using ch
      exact chain_left _ _ ch'
    have withBack : (l++back).Nodup := by
      apply EdgeLists.append_nd ndL
      · change ([v,w,z,u] : List V).Nodup
        have m := (List.nodup_cons.mp distinct).2
        have n := (List.nodup_cons.mp m).2
        exact List.pairwise_reverse.mpr (n.imp Ne.symm)
      · intro x xm y ym eq
        subst y
        have hh : x≠a ∧ x≠b := by
          have ha := (List.nodup_cons.mp distinct).1
          have hb := (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1
          have revmem : x ∈ [u,z,w,v] := by
            change x ∈ ([u,z,w,v] : List V).reverse at ym
            exact List.mem_reverse.mp ym
          exact ⟨fun e => ha (List.mem_cons_of_mem _ (e ▸ revmem)),
            fun e => hb (e ▸ revmem)⟩
        have marked : x ∈ region := by
          have revmem : x ∈ [u,z,w,v] := by
            change x ∈ ([u,z,w,v] : List V).reverse at ym
            exact List.mem_reverse.mp ym
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ revmem)
        have mx : x ∈ out := by
          simp [l,hh.1,hh.2] at xm
          exact xm
        exact outside x mx marked
    have backCh : chain R back :=
      ⟨sym wv,sym zw,sym uz,trivial⟩
    have ll : l.getLast? = some b := by
      change ((a::out)++[b]).getLast? = some b
      rw [List.getLast?_append]; rfl
    have close := chain_join chL backCh ll rfl (sym vb)
    apply noLong
    refine ⟨l++back,a,u,withBack,close,rfl,?_,?_,?_ ,?_⟩
    · rw [List.getLast?_append]; rfl
    · exact sym au
    · simp [l,back] at len sizeTail ⊢
      omega
    · simp [l,back]
  · have all : ∀ {x}, x ∈ p → x ∈ region := by
      intro x hm
      apply Classical.byContradiction
      intro hx
      exact has ⟨x,hm,hx⟩
    have lim := EdgeLists.subLength nd distinct @all
    simp [region] at lim
    omega

theorem nested_ports_contradiction {k n ell : Nat} {G : HostSubgraph k n}
    {B : Vertex k n → Vertex k n → Prop}
    (sym : ∀ {i j}, B i j → B j i) (sub : ∀ {i j}, B i j → G.adj i j)
    (sat : saturated G ell) (large : 7 ≤ ell)
    {a b u z w v : Vertex k n}
    (distinct : ([a,b,u,z,w,v] : List (Vertex k n)).Nodup)
    (au : B a u) (uz : B u z) (zw : B z w) (wv : B w v) (vb : B v b)
    (boundary : ∀ {i j}, B i j → i ∈ ([a,b,u,z,w,v] : List (Vertex k n)) →
      j ∉ ([a,b,u,z,w,v] : List (Vertex k n)) → i=a ∨ i=b)
    (diff : a.1≠w.1) (no : ¬G.adj a w)
    (capture : longPath G.adj ell a w → longPath B ell a w) : False := by
  have nc : ¬longCycle B ell := by
    rintro ⟨l,x,y,nd,ch,hs,he,cl,len,min⟩
    exact sat.1 ⟨l,x,y,nd,chain_mono sub _ ch,hs,he,sub cl,len,min⟩
  have route := capture (paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff no))
  exact nested_detour_forbids_path (R:=B) (a:=a) (b:=b) (u:=u) (z:=z) (w:=w) (v:=v)
    (fun e => sym e) large distinct au uz zw wv vb (fun e => boundary e) nc route

#print axioms nested_detour_forbids_path
#print axioms nested_ports_contradiction
end LowerPath
end LongCyclePartite