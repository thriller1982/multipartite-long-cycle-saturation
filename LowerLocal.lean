import LowerPath
import Alternating

namespace LongCyclePartite
namespace LowerPath
variable {V : Type} {R : V → V → Prop}

theorem internal_split {l : List V} {s t z : V}
    (hs : l.head? = some s) (ht : l.getLast? = some t)
    (zm : z ∈ l) (zs : z ≠ s) (zt : z ≠ t) :
    ∃ (l₀ l₁ : List V) (a b : V), l = l₀ ++ a :: z :: b :: l₁ := by
  induction l generalizing s with
  | nil => cases zm
  | cons a r ih =>
    simp at hs
    subst s
    have zr : z ∈ r := (List.mem_cons.mp zm).resolve_left zs
    cases r with
    | nil => cases zr
    | cons b r =>
      rcases List.mem_cons.mp zr with e | m
      · subst b
        cases r with
        | nil =>
          have he : z = t := Option.some.inj ht
          exact False.elim (zt he)
        | cons c r => exact ⟨[],r,a,c,rfl⟩
      · have hb : (b::r).getLast? = some t := by simpa using ht
        by_cases zz : z = b
        · subst b
          cases r with
          | nil => cases m
          | cons c r => exact ⟨[],r,a,c,rfl⟩
        · obtain ⟨l₀,l₁,u,v,he⟩ := ih (s:=b) rfl hb (List.mem_cons_of_mem _ m) zz
          exact ⟨a::l₀,l₁,u,v,congrArg (List.cons a) he⟩

theorem chain_interval {p a b q : List V} (h : chain R (p++a++b++q)) :
    chain R (a++b) := by
  have t : chain R (p++((a++b)++q)) := by simpa [List.append_assoc] using h
  exact chain_left _ _ (chain_right _ _ t)

theorem internal_neighbors (sym : ∀ {a b}, R a b → R b a) {p : List V} {x y z : V}
    (nd : p.Nodup) (ch : chain R p) (hs : p.head? = some x) (ht : p.getLast? = some y)
    (hm : z ∈ p) (zx : z ≠ x) (zy : z ≠ y) :
    ∃ a b, a ∈ p ∧ b ∈ p ∧ R z a ∧ R z b ∧ a ≠ b := by
  obtain ⟨l,r,a,b,rfl⟩ := internal_split hs ht hm zx zy
  have hc : chain R (a::z::b::r) := chain_right l _ ch
  have hnd := (List.pairwise_append.mp nd).2.1
  refine ⟨a,b,by simp,by simp,sym hc.1,hc.2.1,?_⟩
  intro e
  exact (List.nodup_cons.mp hnd).1 (by simp [e])

def NeighborPair (R : V → V → Prop) (z a b : V) : Prop :=
  a ≠ b ∧ ∀ w, R z w → w=a ∨ w=b

theorem neighbors_exhaust {z a b x y : V}
    (D : NeighborPair R z a b) (e : R z x) (f : R z y) (ne : x ≠ y) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  rcases D.2 x e with rfl|rfl <;> rcases D.2 y f with rfl|rfl
  · exact False.elim (ne rfl)
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact False.elim (ne rfl)

theorem prepend_start_unique {p r : List V} {x : V}
    (nd : (p++x::r).Nodup) (hs : (p++x::r).head? = some x) : p=[] := by
  cases p with
  | nil => rfl
  | cons a q =>
    simp at hs
    subst a
    exact False.elim ((List.nodup_cons.mp nd).1 (by simp))

theorem append_end_unique {p r : List V} {x : V}
    (nd : (p++x::r).Nodup) (he : (p++x::r).getLast? = some x) : r=[] := by
  by_cases r0 : r=[]
  · exact r0
  · have hn := (List.pairwise_append.mp nd).2.1
    have eq : r.getLast? = some x := by
      cases r with
      | nil => cases r0 rfl
      | cons a q => simpa [List.getLast?_append] using he
    exact False.elim ((List.nodup_cons.mp hn).1 (getLast_mem eq))

theorem pair_inside_two {u v z : V} (sym : ∀ {a b}, R a b → R b a)
    (zr : NeighborPair R z u v) (zu : z ≠ u) (zv : z ≠ v)
    {p : List V} (nd : p.Nodup) (ch : chain R p)
    (hs : p.head? = some u) (he : p.getLast? = some v)
    (mem : z ∈ p) : p=[u,z,v] := by
  obtain ⟨l,r,a,b,rfl⟩ := internal_split hs he mem zu zv
  have hc : chain R (a::z::b::r) := chain_right l _ ch
  have hnd := (List.pairwise_append.mp nd).2.1
  have ab : a≠b := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
  rcases neighbors_exhaust zr (sym hc.1) hc.2.1 ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have l0 := prepend_start_unique nd hs
    have r0 := append_end_unique (p:=l++[a,z]) (by simpa [List.append_assoc] using nd)
      (by simpa [List.append_assoc] using he)
    simp [l0,r0]
  · have l0 := prepend_start_unique (p:=l++[a,z]) (by simpa [List.append_assoc] using nd)
      (by simpa [List.append_assoc] using hs)
    have h := congrArg List.length l0
    simp at h

theorem degree_two_pair_same_part {k n ell : Nat} {G : HostSubgraph k n}
    (sat : saturated G ell) (large : 4 ≤ ell)
    {u z v : Vertex k n} (uz : G.adj u z) (zv : G.adj z v)
    (no : ¬G.adj u v) (pair : NeighborPair G.adj z u v) :
    u.1 = v.1 := by
  apply Classical.byContradiction
  intro diff
  have path := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff no)
  obtain ⟨p,nd,ch,hs,he,len⟩ := path
  have zu : z ≠ u := fun h => G.partite uz (congrArg Prod.fst h.symm)
  have zv' : z ≠ v := fun h => G.partite zv (congrArg Prod.fst h)
  by_cases mem : z ∈ p
  · have eq := pair_inside_two G.symmetric pair zu zv' nd ch hs he mem
    rw [eq] at len
    simp at len
    omega
  · have np := Alternating.nodup_add_last p z mem nd
    have cp := chain_append_one ch he (G.symmetric zv)
    apply sat.1
    refine ⟨p++[z],u,z,np,cp,?_,?_,G.symmetric uz,?_,?_⟩
    · cases p with
      | nil => cases hs
      | cons a q => exact hs
    · rw [List.getLast?_append]
      rfl
    · simp
      omega
    · simp
      omega

theorem inside_pair_mem (sym : ∀ {a b}, R a b → R b a)
    {p : List V} {u v z a b : V}
    (nd : p.Nodup) (ch : chain R p) (hs : p.head? = some u) (ht : p.getLast? = some v)
    (zm : z ∈ p) (zu : z ≠ u) (zv : z ≠ v) (degree : NeighborPair R z a b) :
    a ∈ p ∧ b ∈ p := by
  obtain ⟨c,d,cm,dm,ec,ed,ne⟩ := internal_neighbors sym nd ch hs ht zm zu zv
  rcases neighbors_exhaust degree ec ed ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨cm,dm⟩
  · exact ⟨dm,cm⟩

theorem pair_inside_three (sym : ∀ {a b}, R a b → R b a)
    {p : List V} {u v z w : V} (uz : z ≠ u) (vz : z ≠ v)
    (uw : w ≠ u) (vw : w ≠ v)
    (dz : NeighborPair R z u w) (dw : NeighborPair R w z v)
    (nd : p.Nodup) (ch : chain R p) (hs : p.head? = some u) (he : p.getLast? = some v)
    (mem : z ∈ p ∨ w ∈ p) : p=[u,z,w,v] := by
  have zm : z ∈ p := mem.elim id
    (fun m => (inside_pair_mem sym nd ch hs he m uw vw dw).1)
  obtain ⟨l,r,a,b,rfl⟩ := internal_split hs he zm uz vz
  have hc : chain R (a::z::b::r) := chain_right l _ ch
  have hnd := (List.pairwise_append.mp nd).2.1
  have ab : a≠b := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
  rcases neighbors_exhaust dz (sym hc.1) hc.2.1 ab with ⟨au,bw⟩ | ⟨aw,bu⟩
  · subst a
    subst b
    obtain rfl := prepend_start_unique nd hs
    cases r with
    | nil =>
      have e : w=v := Option.some.inj he
      exact False.elim (vw e)
    | cons c r =>
      have h : R w c := hc.2.2.1
      rcases dw.2 c h with cz | cv
      · subst c
        have d : (z::w::z::r).Nodup := (List.nodup_cons.mp hnd).2
        exact False.elim ((List.nodup_cons.mp d).1 (by simp))
      · subst c
        have r0 := append_end_unique (p:=[u,z,w]) (by simpa using nd)
          (by simpa using he)
        simp [r0]
  · subst a
    subst b
    have l0 := prepend_start_unique (p:=l++[w,z]) (by simpa [List.append_assoc] using nd)
      (by simpa [List.append_assoc] using hs)
    have h := congrArg List.length l0
    simp at h

theorem degree_two_pair_same_part_in {k n ell : Nat} {G : HostSubgraph k n}
    {B : Vertex k n → Vertex k n → Prop} (bsym : ∀ {x y}, B x y → B y x)
    (sub : ∀ {x y}, B x y → G.adj x y)
    (sat : saturated G ell) (large : 4 ≤ ell)
    {u z v : Vertex k n} (uz : B u z) (zv : B z v)
    (no : ¬G.adj u v) (pair : NeighborPair B z u v)
    (capture : longPath G.adj ell u v → longPath B ell u v) :
    u.1 = v.1 := by
  apply Classical.byContradiction
  intro diff
  have path := capture (paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ diff no))
  obtain ⟨p,nd,ch,hs,he,len⟩ := path
  have zu : z ≠ u := fun h => G.partite (sub uz) (congrArg Prod.fst h.symm)
  have zv' : z ≠ v := fun h => G.partite (sub zv) (congrArg Prod.fst h)
  by_cases mem : z ∈ p
  · have eq := pair_inside_two bsym pair zu zv' nd ch hs he mem
    rw [eq] at len
    simp at len
    omega
  · have np := Alternating.nodup_add_last p z mem nd
    have cp := chain_append_one ch he (bsym zv)
    apply sat.1
    refine ⟨p++[z],u,z,np,chain_mono sub _ cp,?_,?_,G.symmetric (sub uz),?_,?_⟩
    · cases p with
      | nil => cases hs
      | cons a q => exact hs
    · rw [List.getLast?_append]; rfl
    · simp; omega
    · simp; omega

theorem three_edge_has_shortcut {k n ell : Nat} {G : HostSubgraph k n}
    {B : Vertex k n → Vertex k n → Prop} (bsym : ∀ {x y}, B x y → B y x)
    (sub : ∀ {x y}, B x y → G.adj x y)
    (sat : saturated G ell) (large : 5 ≤ ell)
    {u v z w : Vertex k n}
    (uz : B u z) (zw : B z w) (wv : B w v)
    (noUW : ¬G.adj u w) (noZV : ¬G.adj z v)
    (zu : z ≠ u) (zv : z ≠ v) (wu : w ≠ u) (wv' : w ≠ v)
    (dz : NeighborPair B z u w) (dw : NeighborPair B w z v)
    (cutUW : longPath G.adj ell u w → longPath B ell u w)
    (cutZV : longPath G.adj ell z v → longPath B ell z v)
    (cutUV : longPath G.adj ell u v → longPath B ell u v) :
    G.adj u v := by
  have c1 := degree_two_pair_same_part_in bsym sub sat (by omega) uz zw noUW dz cutUW
  have c2 := degree_two_pair_same_part_in bsym sub sat (by omega) zw wv noZV dw cutZV
  have out : u.1 ≠ v.1 := fun e => G.partite (sub zw) (c2.trans (e.symm.trans c1))
  apply Classical.byContradiction
  intro no
  obtain ⟨p,nd,ch,hs,he,ln⟩ := cutUV (paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ out no))
  by_cases mem : z ∈ p ∨ w ∈ p
  · have eq := pair_inside_three bsym zu zv wu wv' dz dw nd ch hs he mem
    rw [eq] at ln
    simp at ln
    omega
  · simp only [not_or] at mem
    have ndW := Alternating.nodup_add_last p w mem.2 nd
    have notz : z ∉ p++[w] := by
      have neq : z≠w := fun e => G.partite (sub zw) (congrArg Prod.fst e)
      simp [mem.1,neq]
    have ndZ := Alternating.nodup_add_last (p++[w]) z notz ndW
    have chW := chain_append_one ch he (bsym wv)
    have lw : (p++[w]).getLast? = some w := by rw [List.getLast?_append]; rfl
    have chZ := chain_append_one chW lw (bsym zw)
    apply sat.1
    refine ⟨(p++[w])++[z],u,z,ndZ,chain_mono sub _ chZ,?_,?_,
      G.symmetric (sub uz),?_,?_⟩
    · cases p with
      | nil => cases hs
      | cons a q => exact hs
    · rw [List.getLast?_append]; rfl
    · simp; omega
    · simp; omega

#print axioms degree_two_pair_same_part_in
#print axioms three_edge_has_shortcut

#print axioms degree_two_pair_same_part
end LowerPath
end LongCyclePartite