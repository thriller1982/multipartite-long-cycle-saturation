import MatchRoutes
namespace LongCyclePartite
namespace MatchPackets
open MatchCore (Core Right R)
open MatchRoutes (Good)
open Alternating (enum enum_mem enum_nodup)
variable {a t i : Nat}

abbrev Key (t i : Nat) := Fin t ⊕ Fin i

def key : Right t i → Key t i
  | .inl (j,_) => .inl j
  | .inr j => .inr j

def orient : Right t i → Bool
  | .inl (_,b) => b
  | .inr _ => false

def packet (flip : Bool) : Key t i → List (Right t i)
  | .inl j => [.inl (j,flip), .inl (j,!flip)]
  | .inr j => [.inr j]

theorem good_packet (flip : Bool) (x : Key t i) : Good (a:=a) (packet flip x) := by
  cases x with
  | inl j =>
    exact ⟨List.cons_ne_nil _ _,⟨Or.inr (by change (MatchCore.mark (MatchCore.side j flip) (MatchCore.side j (!flip))).isSome = true; rw [MatchCore.mark_mates]; rfl),trivial⟩⟩
  | inr j => exact ⟨List.cons_ne_nil _ _,trivial⟩

@[simp] theorem key_of_mem_packet {f : Bool} {x : Key t i} {b : Right t i}
    (hm : b ∈ packet f x) : key b = x := by
  cases x with
  | inl j =>
    simp [packet] at hm
    rcases hm with rfl | rfl <;> rfl
  | inr j => simp [packet] at hm; subst b; rfl

theorem head_packet (b : Right t i) : (packet (orient b) (key b)).head? = some b := by
  cases b with
  | inl jb => cases jb; rfl
  | inr n => rfl

theorem last_packet (b : Right t i) : (packet (!orient b) (key b)).getLast? = some b := by
  cases b with
  | inl jb => obtain ⟨j,b⟩ := jb; cases b <;> rfl
  | inr n => rfl

def keys (t i : Nat) : List (Key t i) :=
  ((enum t).map Sum.inl) ++ ((enum i).map Sum.inr)

@[simp] theorem keys_length : (keys t i).length = t+i := by simp [keys]

theorem mem_keys (x : Key t i) : x ∈ keys t i := by
  cases x <;> simp [keys,enum_mem]

theorem keys_nd : (keys t i).Nodup := by
  refine EdgeLists.append_nd (EdgeLists.map_nd _ Sum.inl.inj (enum_nodup t))
    (EdgeLists.map_nd _ Sum.inr.inj (enum_nodup i)) ?_
  intro x hx y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
  exact Sum.inl_ne_inr

def packets (f : Key t i → Bool) (ks : List (Key t i)) :=
  ks.map (fun x => packet (f x) x)

theorem packets_good {f : Key t i → Bool} {ks : List (Key t i)}
    {p : List (Right t i)} (h : p ∈ packets f ks) : Good (a:=a) p := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact good_packet _ _

theorem packet_nodup (f : Bool) (x : Key t i) : (packet f x).Nodup := by
  cases x with
  | inl j => cases f <;> simp [packet]
  | inr j => simp [packet]

theorem flatten_nd (f : Key t i → Bool) {ks : List (Key t i)} (nd : ks.Nodup) :
    (packets f ks).flatten.Nodup := by
  induction ks with
  | nil => simp [packets]
  | cons x q ih =>
    obtain ⟨nm,ndq⟩ := List.nodup_cons.mp nd
    change (packet (f x) x ++ (packets f q).flatten).Nodup
    refine EdgeLists.append_nd (packet_nodup _ _) (ih ndq) ?_
    intro u hu v hv e
    subst v
    obtain ⟨p,hp,hm⟩ := List.mem_flatten.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact nm (((key_of_mem_packet hu).symm.trans (key_of_mem_packet hm)) ▸ hj)

theorem packet_perm (x : Key t i) (f g : Bool) : (packet f x).Perm (packet g x) := by
  cases x with
  | inl j =>
    cases f <;> cases g
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _
    · exact List.Perm.swap _ _ _
    · exact List.Perm.refl _
  | inr j => exact List.Perm.refl _

theorem packets_flip (ks : List (Key t i)) (f g : Key t i → Bool) :
    (packets f ks).flatten.Perm (packets g ks).flatten := by
  induction ks with
  | nil => exact List.Perm.refl _
  | cons x q ih =>
    exact (packet_perm x (f x) (g x)).append ih

theorem packets_perm (f : Key t i → Bool) {xs ys : List (Key t i)} (p : xs.Perm ys) :
    (packets f xs).flatten.Perm (packets f ys).flatten := by
  have he := p.flatMap_right (fun k => packet (f k) k)
  have fEq : ∀ q : List (Key t i), q.flatMap (fun x => packet (f x) x) = (packets f q).flatten := by
    intro q
    induction q with
    | nil => rfl
    | cons x q ih =>
      change packet (f x) x ++ q.flatMap _ = packet (f x) x ++ (packets f q).flatten
      rw [ih]
  rwa [fEq,fEq] at he

theorem full_length (f : Key t i → Bool) :
    (packets f (keys t i)).flatten.length = 2*t+i := by
  have he := (packets_flip (keys t i) f (fun _ => false)).length_eq
  rw [he]
  have pl : ∀ (ps : List (Fin t)), ((ps.map (fun j => packet false (Sum.inl (β:=Fin i) j))).flatten).length = 2*ps.length := by
    intro ps
    induction ps with
    | nil => rfl
    | cons j q ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_append,ih,List.length_cons]
      have e : (packet false (Sum.inl (β:=Fin i) j)).length = 2 := rfl
      omega
  have sl : ∀ (ps : List (Fin i)), ((ps.map (fun j => packet false (Sum.inr (α:=Fin t) j))).flatten).length = ps.length := by
    intro ps
    induction ps with
    | nil => rfl
    | cons j q ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_append,ih,List.length_cons]
      have e : (packet false (Sum.inr (α:=Fin t) j)).length = 1 := rfl
      omega
  unfold keys packets
  rw [List.map_append,List.map_map,List.map_map,List.flatten_append,List.length_append]
  simpa only [Function.comp_def,pl,sl,Alternating.enum_length]

theorem two_front {X : Type} [DecidableEq X] {u v : X} {xs : List X}
    (nd : xs.Nodup) (um : u ∈ xs) (vm : v ∈ xs) (uv : u ≠ v) :
    xs.Perm (u::v::(xs.erase u).erase v) :=
  (List.perm_cons_erase um).trans
    ((List.perm_cons_erase (nd.mem_erase_iff.mpr ⟨uv.symm,vm⟩)).cons u)

theorem ends_perm {X : Type} [DecidableEq X] {u v : X} {xs : List X}
    (nd : xs.Nodup) (um : u ∈ xs) (vm : v ∈ xs) (uv : u ≠ v) :
    xs.Perm ((u::(xs.erase u).erase v) ++ [v]) := by
  have f := two_front nd um vm uv
  have p := List.perm_append_comm (l₁:=[v]) (l₂:=(xs.erase u).erase v)
  exact f.trans (p.cons u)

theorem distinct_route {b z : Right t i} (h : t+i = a+1) (ne : key b ≠ key z) :
    longPath (R (a:=a)) (a+2*t+i) (.inr b) (.inr z) := by
  obtain ⟨mid,perm⟩ : ∃ mid, (keys t i).Perm ((key b :: mid) ++ [key z]) :=
    ⟨_,ends_perm keys_nd (mem_keys (key b)) (mem_keys (key z)) ne⟩
  let f := fun j => if j = key b then orient b else !orient z
  let front := packets f (key b :: mid)
  let back := packet (!orient z) (key z)
  have fp := packets_perm f perm
  have fnd := flatten_nd f (perm.nodup keys_nd)
  have fp_eq : (packets f ((key b :: mid) ++ [key z])).flatten = front.flatten ++ back := by
    simp [packets,front,back,f,ne.symm]
  change (packets f (keys t i)).flatten.Perm (packets f ((key b :: mid) ++ [key z])).flatten at fp
  change (packets f ((key b :: mid) ++ [key z])).flatten.Nodup at fnd
  rw [fp_eq] at fp fnd
  have sz : front.length = a := by
    have le := perm.length_eq
    simp [front,packets] at le ⊢
    omega
  have len := fp.length_eq
  rw [full_length] at len
  apply MatchRoutes.right_right_from_blocks front back (packet (orient b) (key b)) b z sz
    (by omega) fnd (fun _ => packets_good) (good_packet _ _)
  · simp [front,packets,f]
  · exact head_packet b
  · exact last_packet z

theorem pair_if_same {b z : Right t i} (eq : key b = key z) (ne : b ≠ z) :
    packet (orient b) (key b) = [b,z] := by
  cases b with
  | inr b =>
    cases z with
    | inr z =>
      have e : b = z := Sum.inr.inj eq
      exact False.elim (ne (congrArg Sum.inr e))
    | inl z => cases eq
  | inl b =>
    cases z with
    | inr z => cases eq
    | inl z =>
      obtain ⟨j,b⟩ := b
      obtain ⟨k,z⟩ := z
      have e : j = k := Sum.inl.inj eq
      subst k
      cases b <;> cases z
      · exact False.elim (ne rfl)
      · rfl
      · rfl
      · exact False.elim (ne rfl)

theorem chord_if_same {b z : Right t i} (eq : key b = key z) (ne : b ≠ z) :
    R (a:=a) (.inr b) (.inr z) := by
  have g : Good (a:=a) [b,z] := by
    rw [← pair_if_same eq ne]
    exact good_packet _ _
  exact g.2.1

theorem same_route {b z : Right t i} (h : t+i = a+1) (ip : 0 < i)
    (eq : key b = key z) (ne : b ≠ z) :
    longPath (R (a:=a)) (a+2*t+i-1) (.inr b) (.inr z) := by
  let d : Fin i := ⟨0,ip⟩
  have nd : key b ≠ .inr d := by
    intro he
    have e := pair_if_same eq ne
    rw [he] at e
    simp [packet] at e
  obtain ⟨mid,perm⟩ : ∃ mid, (keys t i).Perm ((key b :: mid) ++ [.inr d]) :=
    ⟨_,ends_perm keys_nd (mem_keys (key b)) (mem_keys (.inr d)) nd⟩
  let f := fun _ : Key t i => orient b
  let front := [b] :: packets f mid
  let back := [z]
  have fp := packets_perm f perm
  have fnd := flatten_nd f (perm.nodup keys_nd)
  have eql : (packets f ((key b :: mid) ++ [.inr d])).flatten =
      b :: z :: (packets f mid).flatten ++ [.inr d] := by
    change packet (orient b) (key b) ++ (packets f (mid ++ [.inr d])).flatten = _
    rw [pair_if_same eq ne]
    simp [packets,packet]
  rw [eql] at fp fnd
  have fn : (b :: z :: (packets f mid).flatten).Nodup := by
    apply List.Nodup.sublist
    · exact List.sublist_append_left _ [.inr d]
    · exact fnd
  have rot : (b :: z :: (packets f mid).flatten).Perm (front.flatten ++ back) := by
    exact (List.perm_append_comm (l₁:=[z]) (l₂:=(packets f mid).flatten)).cons b
  have sz : front.length = a := by
    have le := perm.length_eq
    simp [front,packets] at le ⊢
    omega
  have len := fp.length_eq
  rw [full_length] at len
  have rr := rot.length_eq
  simp only [List.length_cons] at rr
  have len' : a+2*t+i-1 ≤ (front.flatten ++ back).length + a := by
    simp only [List.length_cons,List.length_append,List.length_singleton,List.length_nil] at len
    omega
  apply MatchRoutes.right_right_from_blocks front back [b] b z sz len' (rot.nodup fn) ?_
    ⟨List.cons_ne_nil _ _,trivial⟩ rfl rfl rfl
  intro p hp
  rcases List.mem_cons.mp hp with rfl | pm
  · exact ⟨List.cons_ne_nil _ _,trivial⟩
  · exact packets_good pm

theorem right_right {b z : Right t i} (h : t+i = a+1) (ip : 0 < i)
    (ne : b ≠ z) : longPath (R (a:=a)) (a+2*t+i-1) (.inr b) (.inr z) := by
  by_cases same : key b = key z
  · exact same_route h ip same ne
  · exact path_weaken (Nat.sub_le _ _) (distinct_route h same)

theorem right_left {b : Right t i} (z : Fin a) (h : t+i = a+1)
    (spare : ∃ d : Fin i, key b ≠ .inr d) :
    longPath (R (a:=a)) (a+2*t+i-1) (.inr b) (.inl z) := by
  obtain ⟨d,nd⟩ := spare
  obtain ⟨mid,perm⟩ : ∃ mid, (keys t i).Perm ((key b :: mid) ++ [.inr d]) :=
    ⟨_,ends_perm keys_nd (mem_keys (key b)) (mem_keys (.inr d)) nd⟩
  let f := fun _ : Key t i => orient b
  let front := packets f (key b :: mid)
  have fp := packets_perm f perm
  have fnd := flatten_nd f (perm.nodup keys_nd)
  have eql : (packets f ((key b :: mid) ++ [.inr d])).flatten =
      front.flatten ++ [.inr d] := by
    simp [packets,front,packet]
  rw [eql] at fp fnd
  have fn : front.flatten.Nodup :=
    fnd.sublist (List.sublist_append_left _ _)
  have sz : front.length = a := by
    have le := perm.length_eq
    simp [front,packets] at le ⊢
    omega
  have len := fp.length_eq
  rw [full_length,List.length_append,List.length_singleton] at len
  exact MatchRoutes.right_left_from_blocks front (packet (orient b) (key b)) b z sz
    (by omega) fn (fun _ => packets_good) rfl (head_packet b)

#print axioms same_route
#print axioms right_left

#print axioms distinct_route
end MatchPackets
end LongCyclePartite