import LowerResidueTwoMain
import FlowerCutCounting

namespace LongCyclePartite.ResidueThreeCut
open LowerPath
open FlowerBase.InsertPath (steps steps_chain steps_nodup steps_oriented)

variable {V : Type}

def switchCount (f : V→Bool) : List V→Nat
  | a::b::q => (if f a=f b then 0 else 1)+switchCount f (b::q)
  | _ => 0

theorem switch_count_edges (f : V→Bool) (p : List V) :
    switchCount f p = ((steps p).filter (fun e => f e.1 != f e.2)).length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b q =>
      simp only [switchCount,steps,List.filter_cons]
      cases ha : f a <;> cases hb : f b <;> simp [ha,hb,←ih,Nat.add_comm]

theorem switch_count_mod (f : V→Bool) {p : List V} {a b : V}
    (h : p.head?=some a) (t : p.getLast?=some b) :
    switchCount f p % 2=(if f a=f b then 0 else 1) := by
  induction p generalizing a with
  | nil => cases h
  | cons u p ih =>
    have au : u=a := Option.some.inj h
    subst u
    cases p with
    | nil =>
      have ab : a=b := Option.some.inj t
      simp [switchCount,ab]
    | cons v q =>
      have last : (v::q).getLast?=some b := by simpa using t
      have mid := ih rfl last
      simp only [switchCount]
      cases fa : f a <;> cases fv : f v <;> cases fb : f b <;> simp [fa,fv,fb] at mid ⊢ <;> omega

theorem mono_switch_none (f : V→Bool) {p : List V} {a : V}
    (h : p.head?=some a) (zero : switchCount f p=0) :
    ∀ u∈p,f u=f a := by
  induction p generalizing a with
  | nil => cases h
  | cons u p ih =>
    have ua : u=a := Option.some.inj h
    subst u
    intro v vm
    rcases List.mem_cons.mp vm with rfl|vm
    · rfl
    · cases p with
      | nil => cases vm
      | cons w q =>
        change (if f a=f w then 0 else 1)+switchCount f (w::q)=0 at zero
        by_cases e : f a=f w
        · have c : switchCount f (w::q)=0 := by rw [if_pos e] at zero; omega
          exact (ih rfl c v vm).trans e.symm
        · rw [if_neg e] at zero
          omega

theorem one_switch_split (f : V→Bool) {p : List V} {a b : V}
    (h : p.head?=some a) (t : p.getLast?=some b)
    (fa : f a=true) (fb : f b=false) (one : switchCount f p≤1) :
    ∃ l r, p=l++r ∧ l.head?=some a ∧ r.getLast?=some b ∧
      (∀ u∈l,f u=true) ∧ (∀ u∈r,f u=false) := by
  induction p generalizing a with
  | nil => cases h
  | cons u p ih =>
    have ua : u=a := Option.some.inj h
    subst u
    cases p with
    | nil =>
      have ab : a=b := Option.some.inj t
      exact False.elim (Bool.noConfusion (fa.symm.trans (ab.symm ▸ fb)))
    | cons v q =>
      have last : (v::q).getLast?=some b := by simpa using t
      change (if f a=f v then 0 else 1)+switchCount f (v::q)≤1 at one
      cases fv : f v
      · have e : f a≠f v := by simp [fa,fv]
        rw [if_neg e] at one
        have zz : switchCount f (v::q)=0 := by omega
        exact ⟨[a],v::q,rfl,rfl,last,(by intro z zm; simpa [List.mem_singleton.mp zm] using fa),
          fun z zm => (mono_switch_none f (p:=v::q) (a:=v) rfl zz z zm).trans fv⟩
      · have e : f a=f v := by simp [fa,fv]
        rw [if_pos e] at one
        obtain ⟨l,r,split,lh,rt,lf,rf⟩ := ih rfl last fv (by omega)
        exact ⟨a::l,r,congrArg (List.cons a) split,rfl,rt,
          (by intro z zm; rcases List.mem_cons.mp zm with rfl|m; exact fa; exact lf z m),rf⟩

def crossKey (f : V→Bool) (e : V×V) : V×V := if f e.1 then e else (e.2,e.1)

theorem crossKey_agrees (f : V→Bool) {a b : V} (ne : f a≠f b) :
    crossKey f (a,b)=crossKey f (b,a) := by
  cases ha : f a <;> cases hb : f b <;> simp_all [crossKey]

theorem crossKey_eq_cases (f : V→Bool) {e g : V×V} (h : crossKey f e=crossKey f g) :
    e=g ∨ e=(g.2,g.1) := by
  rcases e with ⟨a,b⟩
  rcases g with ⟨c,d⟩
  by_cases aT : f a=true <;> by_cases cT : f c=true
  · exact Or.inl (by simpa [crossKey,aT,cT] using h)
  · exact Or.inr (by simpa [crossKey,aT,cT] using h)
  · simp [crossKey,aT,cT] at h
    exact Or.inr (Prod.ext h.2 h.1)
  · simp [crossKey,aT,cT] at h
    exact Or.inl (Prod.ext h.2 h.1)

def restricted (R : V→V→Prop) (f : V→Bool) (C : List (V×V)) (a b : V) : Prop :=
  R a b ∧ (f a=f b ∨ crossKey f (a,b)∈C)

theorem restricted_symm {R : V→V→Prop} (rs : ∀ {a b},R a b → R b a)
    {f : V→Bool} {C : List (V×V)} {a b : V} (e : restricted R f C a b) :
    restricted R f C b a := by
  refine ⟨rs e.1,?_⟩
  by_cases h : f a=f b
  · exact Or.inl h.symm
  · exact Or.inr (crossKey_agrees f h ▸ e.2.resolve_left h)

variable [BEq V] [LawfulBEq V]

theorem restricted_switch_bound {R : V→V→Prop} {f : V→Bool} {C : List (V×V)}
    {p : List V} (nd : p.Nodup) (c : chain (restricted R f C) p) :
    switchCount f p≤C.length := by
  let L := (steps p).filter (fun e => f e.1 != f e.2)
  have mapped : (L.map (crossKey f)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((steps_nodup nd).filter _)
    intro a b am bm ne eq
    rcases crossKey_eq_cases f eq with h|h
    · exact ne h
    · have em : a∈steps p := (List.mem_filter.mp am).1
      have fm : b∈steps p := (List.mem_filter.mp bm).1
      have flip : (a.2,a.1)=b := by rw [h]
      exact steps_oriented nd a.1 a.2 em (flip.symm ▸ fm)
  have bound := sub_length_left_nodup mapped (fun {e} em => by
    obtain ⟨t,tm,eq⟩ := List.mem_map.mp em
    have m := List.mem_filter.mp tm
    have w := steps_chain c m.1
    have d : f t.1 ≠ f t.2 := by simpa using m.2
    exact eq ▸ w.2.resolve_left d)
  simpa [L,switch_count_edges] using bound

#print axioms switch_count_mod
#print axioms one_switch_split
#print axioms restricted_switch_bound
end LongCyclePartite.ResidueThreeCut


