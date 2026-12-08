import MatchPackets
namespace LongCyclePartite
namespace MatchHost

open MatchCore (Core Right R)
open MatchPackets (key)
open Alternating (enum enum_mem enum_nodup)
open EdgeLists
variable {a t i k n : Nat}

structure Params (a t i k n : Nat) where
  hk : 3 ≤ k
  ha : 2 ≤ a
  ht : 0 < t
  hi : 0 < i
  bn : a+1 ≤ n
  bal : t+i = a+1
  cap : k ≤ 2*t + (if i=1 then 0 else i)

def ell (a t i : Nat) : Nat := a+2*t+i

def bfalse (j : Fin t) : Right t i := .inl (j,false)
def btrue (j : Fin t) : Right t i := .inl (j,true)
def biso (j : Fin i) : Right t i := .inr j

def matched (t i : Nat) : List (Right t i) :=
  ((enum t).map bfalse) ++ ((enum t).map btrue)

def rightList (t i : Nat) : List (Right t i) := matched t i ++ ((enum i).map biso)

theorem matched_nd : (matched t i).Nodup := by
  refine append_nd (map_nd _ (fun h => congrArg Prod.fst (Sum.inl.inj h)) (enum_nodup t))
    (map_nd _ (fun h => congrArg Prod.fst (Sum.inl.inj h)) (enum_nodup t)) ?_
  intro u hu v hv e
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨j',_,rfl⟩ := List.mem_map.mp hv
  have xx := congrArg Prod.snd (Sum.inl.inj e)
  cases xx

theorem right_nd : (rightList t i).Nodup := by
  refine append_nd matched_nd (map_nd _ Sum.inr.inj (enum_nodup i)) ?_
  intro u hu v hv e
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  rcases List.mem_append.mp hu with hm|hm
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    cases e
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    cases e

theorem right_mem (b : Right t i) : b ∈ rightList t i := by
  cases b with
  | inl jb =>
    obtain ⟨j,b⟩ := jb
    cases b
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem bfalse (enum_mem j)))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem btrue (enum_mem j)))
  | inr d => exact List.mem_append_right _ (List.mem_map_of_mem biso (enum_mem d))

@[simp] theorem right_size : (rightList t i).length = 2*t+i := by simp [rightList,matched]; omega

def allowed (t i : Nat) : List (Right t i) :=
  if i=1 then matched t i else rightList t i

theorem allowed_nd : (allowed t i).Nodup := by
  by_cases e : i=1 <;> simp [allowed,e,matched_nd,right_nd]

theorem allowed_len : (allowed t i).length = 2*t + (if i=1 then 0 else i) := by
  by_cases e : i=1 <;> simp [allowed,e,matched] <;> omega

theorem allowed_matched (b : Right t i) (h : b ∈ matched t i) : b ∈ allowed t i := by
  by_cases e : i=1 <;> simp [allowed,e,rightList,h]

theorem allowed_spare (P : Params a t i k n) (b : Right t i) (bm : b ∈ allowed t i) :
    ∃ d : Fin i, key b ≠ .inr d := by
  cases b with
  | inl jb => exact ⟨⟨0,P.hi⟩,Sum.inl_ne_inr⟩
  | inr c =>
    let d : Fin i := if c.val = 0 then ⟨1,by
      have ip := P.hi
      by_cases ie : i=1
      · simp [allowed,ie,matched,btrue,bfalse] at bm
      · omega⟩ else ⟨0,P.hi⟩
    refine ⟨d,?_⟩
    intro e
    have ep := congrArg Fin.val (Sum.inr.inj e)
    by_cases h : c.val=0 <;> simp [d,h] at ep

def embed (P : Params a t i k n) : Core a t i → Vertex k n
  | .inl x => OddHost.aVertex P.hk (by have := P.bn; omega) x
  | .inr (.inl (j,false)) =>
    (⟨1,by have := P.hk; omega⟩,⟨j.val,by have := j.isLt; have := P.bn; have := P.bal; omega⟩)
  | .inr (.inl (j,true)) =>
    (⟨2,by have := P.hk; omega⟩,⟨j.val,by have := j.isLt; have := P.bn; have := P.bal; omega⟩)
  | .inr (.inr d) =>
    (⟨2,by have := P.hk; omega⟩,⟨t+d.val,by have := d.isLt; have := P.bn; have := P.bal; omega⟩)

theorem embed_inj (P : Params a t i k n) {x y : Core a t i}
    (h : embed P x = embed P y) : x = y := by
  have p := congrArg (fun x : Vertex k n => x.1.val) h
  have s := congrArg (fun x : Vertex k n => x.2.val) h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Fin.ext s)
    | inr y =>
      cases y with
      | inr y => simp [embed,OddHost.aVertex] at p
      | inl y => obtain ⟨j,b⟩ := y; cases b <;> simp [embed,OddHost.aVertex] at p
  | inr x =>
    cases y with
    | inl y =>
      cases x with
      | inr x => simp [embed,OddHost.aVertex] at p
      | inl x => obtain ⟨j,b⟩ := x; cases b <;> simp [embed,OddHost.aVertex] at p
    | inr y =>
      cases x with
      | inr x =>
        cases y with
        | inr y =>
          simp [embed] at s
          exact congrArg Sum.inr (congrArg Sum.inr (Fin.ext s))
        | inl y =>
          obtain ⟨j,b⟩ := y
          cases b
          · simp [embed] at p
          · have jl := j.isLt
            simp [embed] at s
            omega
      | inl x =>
        obtain ⟨j,b⟩ := x
        cases y with
        | inr y =>
          cases b
          · simp [embed] at p
          · have jl := j.isLt
            simp [embed] at s
            omega
        | inl y =>
          obtain ⟨j',b'⟩ := y
          cases b <;> cases b' <;> simp [embed] at p s ⊢
          · exact Fin.ext s
          · exact Fin.ext s

theorem differentSides (P : Params a t i k n) (x : Fin a) (b : Right t i) :
    (embed P (.inl x)).1 ≠ (embed P (.inr b)).1 := by
  intro e
  have ev := congrArg Fin.val e
  cases b with
  | inr d => simp [embed,OddHost.aVertex] at ev
  | inl jb => obtain ⟨j,b⟩ := jb; cases b <;> simp [embed,OddHost.aVertex] at ev

theorem relation_cross (P : Params a t i k n) {x y : Core a t i} (e : R x y) :
    (embed P x).1 ≠ (embed P y).1 := by
  rcases e with alt|mark
  · cases x <;> cases y
    · cases alt
    · exact differentSides P _ _
    · exact (differentSides P _ _).symm
    · cases alt
  · cases he : MatchCore.mark x y with
    | none => simp [he] at mark
    | some j =>
      obtain ⟨b,rfl,rfl⟩ := MatchCore.mark_shape he
      intro ee
      have pp := congrArg Fin.val ee
      cases b <;> simp [MatchCore.side,embed] at pp

theorem supportIndex_bound {j : Nat} (hk : 3 ≤ k) (hj : j < k) :
    (if j=2 then 0 else if j=0 then 2 else j) < k := by
  split <;> try omega
  split <;> omega

def ridx (j : Nat) := if j=2 then 0 else if j=0 then 2 else j

theorem ridx_inj {x y : Nat} (h : ridx x = ridx y) : x = y := by
  by_cases x0 : x=0 <;> by_cases y0 : y=0 <;> by_cases x2 : x=2 <;> by_cases y2 : y=2 <;>
    simp [ridx,x0,y0,x2,y2] at h <;> omega

structure Placement (P : Params a t i k n) where
  root : Fin k → Right t i
  inj : ∀ {x y}, root x = root y → x = y
  allowed_mem : ∀ x, root x ∈ allowed t i
  other : ∀ x, (embed P (.inr (root x))).1 ≠ x

theorem has_placement (P : Params a t i k n) : Nonempty (Placement P) := by
  let j₀ : Fin t := ⟨0,P.ht⟩
  let l := allowed t i
  let u : Right t i := bfalse j₀
  let v : Right t i := btrue j₀
  have uv : u ≠ v := by
    intro eq
    have q := congrArg Prod.snd (Sum.inl.inj eq)
    cases q
  have um : u ∈ l := allowed_matched _ (List.mem_append_left _ (List.mem_map_of_mem _ (enum_mem j₀)))
  have vm : v ∈ l := allowed_matched _ (List.mem_append_right _ (List.mem_map_of_mem _ (enum_mem j₀)))
  obtain ⟨tail,perm⟩ : ∃ tail, l.Perm (u::v::tail) :=
    ⟨_,MatchPackets.two_front allowed_nd um vm uv⟩
  let qs := u::v::tail
  have qnd := perm.nodup allowed_nd
  have len : k ≤ qs.length := by
    have le := perm.length_eq
    change (allowed t i).length = qs.length at le
    rw [allowed_len] at le
    have h := P.cap
    omega
  let f := fun x : Fin k => qs[ridx x.val]'(Nat.lt_of_lt_of_le (supportIndex_bound P.hk x.isLt) len)
  have fmem (x : Fin k) : f x ∈ l := (perm.mem_iff).mpr (List.getElem_mem _)
  refine ⟨⟨f,?_,fmem,?_⟩⟩
  · intro x y he
    apply Fin.ext
    apply ridx_inj
    have hx : ridx x.val < qs.length :=
      Nat.lt_of_lt_of_le (supportIndex_bound P.hk x.isLt) len
    have hy : ridx y.val < qs.length :=
      Nat.lt_of_lt_of_le (supportIndex_bound P.hk y.isLt) len
    by_cases le : ridx x.val = ridx y.val
    · exact le
    · rcases Nat.lt_or_gt_of_ne le with lt|gt
      · exact False.elim ((List.pairwise_iff_getElem.mp qnd) _ _ hx hy lt he)
      · exact False.elim ((List.pairwise_iff_getElem.mp qnd) _ _ hy hx gt he.symm)
  · intro x e
    have ee := congrArg Fin.val e
    by_cases x1 : x.val=1
    · have h : f x = v := by simp [f,ridx,x1,qs]
      simp [h,v,embed,btrue,x1] at ee
    · by_cases x2 : x.val=2
      · have h : f x = u := by simp [f,ridx,x2,qs]
        simp [h,u,embed,bfalse,x2] at ee
      · cases q : f x with
        | inr d => simp [q,embed,x2,Ne.symm x2] at ee
        | inl jb =>
          obtain ⟨j,b⟩ := jb
          cases b <;> simp [q,embed,x1,x2,Ne.symm x1,Ne.symm x2] at ee

#print axioms has_placement
end MatchHost
end LongCyclePartite