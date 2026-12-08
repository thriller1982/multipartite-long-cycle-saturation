import LowerResidueTwoActual
import LowerResidueTwoAllocation
import EvenLegs

namespace LongCyclePartite
namespace LowerPath

theorem countCharges_le_one_of_unique {V J : Type} [BEq V] [LawfulBEq V]
    {tickets : List J} (nd : tickets.Nodup) (assign : J→V) (x : V)
    (one : ∀ e∈tickets, ∀ f∈tickets, assign e=x → assign f=x → e=f) :
    countCharges tickets assign x≤1 := by
  rw [countCharges_filter]
  let L := tickets.filter (fun t => x==assign t)
  change L.length≤1
  cases eq : L with
  | nil => simp
  | cons e rest =>
    cases rest with
    | nil => simp
    | cons f tail =>
      have em : e∈tickets.filter (fun t => x==assign t) := by change e∈L; simp [eq]
      have fm : f∈tickets.filter (fun t => x==assign t) := by change f∈L; simp [eq]
      have eg := List.mem_filter.mp em
      have fg := List.mem_filter.mp fm
      have same := one e eg.1 f fg.1 (beq_iff_eq.mp eg.2).symm (beq_iff_eq.mp fg.2).symm
      have nn : (e::f::tail).Nodup := by rw [←eq]; exact nd.filter _
      exact False.elim ((List.nodup_cons.mp nn).1 (by simp [same]))

namespace Skeleton
variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}

def residueRank (Q : Skeleton G A vs es) (x : CoreV k n) : Nat :=
  if 3≤degreeAt Q.simpleEdges x ∨ 3≤degreeAt Q.extraEdges x then 2
  else if degreeAt Q.extraEdges x=2 then 1 else 0

def residueEnds (Q : Skeleton G A vs es) (e : CoreV k n×CoreV k n) : CoreV k n×CoreV k n :=
  endsKey (Q.get (.double e))

theorem residue_touch {Q : Skeleton G A vs es} {e : CoreV k n×CoreV k n} {x : CoreV k n} :
    (x=(Q.residueEnds e).1 ∨ x=(Q.residueEnds e).2) ↔
    (x=(Q.get (.double e)).a ∨ x=(Q.get (.double e)).b) := by
  rcases endsKey_ends (Q.get (.double e)) with ⟨a,b⟩|⟨a,b⟩ <;>
    simp only [residueEnds,a,b,or_comm]

theorem residue_one_rank {Q : Skeleton G A vs es} {x : CoreV k n}
    (good : 2≤degreeAt Q.simpleEdges x) (low : Q.residueRank x<2) :
    degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x≤2 := by
  unfold residueRank at low
  split at low
  · omega
  · rename_i neg
    exact ⟨by omega,by omega⟩

theorem residue_allocate_from_serial {ell : Nat}
    (Q : Skeleton G A vs es) (sat : saturated G ell) (el : 5≤ell)
    (bm : MaximalRobust G.adj A) (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length) (five : 5≤(highListOf G A vs).length)
    (exactE : ExactEdges G es) (noBad : Q.OnlyBadExcluded)
    (serialBundle : ∀ {e f x}, e∈doubleEdges G A es → f∈doubleEdges G A es →
      Q.residueRank x=1 →
      (x=(Q.residueEnds e).1 ∨ x=(Q.residueEnds e).2) →
      (x=(Q.residueEnds f).1 ∨ x=(Q.residueEnds f).2) →
      Q.residueRank (Q.residueEnds e).1<2 → Q.residueRank (Q.residueEnds e).2<2 →
      Q.residueRank (Q.residueEnds f).1<2 → Q.residueRank (Q.residueEnds f).2<2 →
      Q.residueEnds e=Q.residueEnds f) :
    ∃ assign : CoreV k n×CoreV k n → CoreV k n,
      (∀ e∈doubleEdges G A es, assign e∈highListOf G A vs) ∧
      (∀ e∈doubleEdges G A es, assign e=(Q.get (.double e)).a ∨ assign e=(Q.get (.double e)).b) ∧
      (∀ x∈highListOf G A vs, ResidueTwo.allowed (degreeAt Q.simpleEdges x) (degreeAt Q.extraEdges x)
        (countCharges (doubleEdges G A es) assign x)) := by
  classical
  let X := highListOf G A vs
  let D := doubleEdges G A es
  let R := Q.residueRank
  let ends := Q.residueEnds
  let F := ResidueTwo.allocate D ends R
  have dnd : D.Nodup := (edge_inside_nd exactE.1 A).filter _
  have minU : ∀ x∈X, 2≤degreeAt Q.simpleEdges x := Q.simple_min_two sat el bm vn size five
  have key {e} (em : e∈D) : ThreadKey.double e∈Q.extra := Q.doubleIn e.1 e.2 em
  have endHi {e} (em : e∈D) : (ends e).1∈X ∧ (ends e).2∈X := by
    have m := Q.extra_support all (ends e) (List.mem_map_of_mem _ (key em))
    exact m
  have pos {e x} (em : e∈D) (t : x=(ends e).1 ∨ x=(ends e).2) :
      1≤degreeAt Q.extraEdges x := Q.touches_gives_positive (key em) (residue_touch.mp t)
  have zero {e x} (em : e∈D) (t : x=(ends e).1 ∨ x=(ends e).2) (hz : R x=0) :
      degreeAt Q.simpleEdges x=2 ∧ degreeAt Q.extraEdges x=1 := by
    have hs : x∈X := t.elim (fun n => n.symm ▸ (endHi em).1) (fun n => n.symm ▸ (endHi em).2)
    have lo := minU x hs
    have p := pos em t
    unfold R residueRank at hz
    split at hz
    · omega
    · split at hz <;> omega
  have eligible : ∀ e∈D, 1≤R (ends e).1 ∨ 1≤R (ends e).2 := by
    intro e em
    by_cases left : 1≤R (ends e).1
    · exact Or.inl left
    · apply Or.inr
      by_cases right : 1≤R (ends e).2
      · exact right
      · exfalso
        obtain ⟨h1,h2⟩ := zero em (Or.inl rfl) (by omega)
        obtain ⟨h3,h4⟩ := zero em (Or.inr rfl) (by omega)
        have g : degreeAt Q.simpleEdges (Q.get (.double e)).a=2 ∧
            degreeAt Q.extraEdges (Q.get (.double e)).a=1 ∧
            degreeAt Q.simpleEdges (Q.get (.double e)).b=2 ∧
            degreeAt Q.extraEdges (Q.get (.double e)).b=1 := by
          rcases endsKey_ends (Q.get (.double e)) with ⟨a,b⟩|⟨a,b⟩
          · simpa [ends,residueEnds,a,b] using And.intro h1 (And.intro h2 (And.intro h3 h4))
          · simpa [ends,residueEnds,a,b] using And.intro h3 (And.intro h4 (And.intro h1 h2))
        exact noBad e.1 e.2 em g
  let sig := endsKey ∘ Q.get
  have loops : ∀ j∈Q.extra,(sig j).1≠(sig j).2 := by
    intro j jm ne
    have h := localThread_distinct (Q.sound j (Q.extraSub j jm))
    rcases endsKey_ends (Q.get j) with ⟨a,b⟩|⟨a,b⟩
    · exact h (a.trans (ne.trans b.symm))
    · exact h (a.trans (ne.symm.trans b.symm))
  have dup {e f} (em : e∈D) (fm : f∈D) (ne : e≠f) (same : ends e=ends f) :
      1≤R (ends e).1 ∧ 1≤R (ends e).2 := by
    have atPort {x} (p : x=(ends e).1 ∨ x=(ends e).2) : 1≤R x := by
      by_cases h : 1≤R x
      · exact h
      · have z := (zero em p (by omega)).2
        have y : x=(ends f).1 ∨ x=(ends f).2 := by rw [←same]; exact p
        exact False.elim (ne (ThreadKey.double.inj
          (extra_has_at_most_one Q (key em) (key fm) (residue_touch.mp p) (residue_touch.mp y) z)))
    exact ⟨atPort (Or.inl rfl),atPort (Or.inr rfl)⟩
  have atMost {e} (em : e∈D) (pi : R (ends e).1=1 ∨ R (ends e).2=1) :
      (ResidueTwo.inBundle D ends (ends e)).length≤2 := by
    obtain ⟨x,xp,one⟩ : ∃ x, (x=(ends e).1 ∨ x=(ends e).2) ∧ R x=1 :=
      pi.elim (fun p => ⟨_,Or.inl rfl,p⟩) (fun p => ⟨_,Or.inr rfl,p⟩)
    have h := (residue_one_rank (minU x (xp.elim (fun e' => e'.symm ▸ (endHi em).1)
      (fun e' => e'.symm ▸ (endHi em).2))) (by omega : R x<2)).2
    let J := ResidueTwo.inBundle D ends (ends e)
    let K := Q.extra.filter (fun t => x==(sig t).1 || x==(sig t).2)
    have eqD : degreeAt Q.extraEdges x=K.length := degreeAt_filter_edges Q.extra sig x loops
    have sub : ∀ {y}, y∈J.map ThreadKey.double → y∈K := by
      intro y ym
      obtain ⟨t,tm,rfl⟩ := List.mem_map.mp ym
      have p := List.mem_filter.mp tm
      have same : ends t=ends e := beq_iff_eq.mp p.2
      have a : x=(ends t).1 ∨ x=(ends t).2 := by rw [same]; exact xp
      exact List.mem_filter.mpr ⟨key p.1,by simpa [sig,ends,residueEnds] using a⟩
    have nd : (J.map ThreadKey.double).Nodup :=
      EdgeLists.map_nd _ (fun h => ThreadKey.double.inj h) (dnd.filter _)
    have le := sub_length_left_nodup nd @sub
    rw [List.length_map,←eqD] at le
    exact Nat.le_trans le h
  have loc : ∀ e∈D, F e=(ends e).1 ∨ F e=(ends e).2 :=
    fun e em => (ResidueTwo.allocate_eligible D ends R e (eligible e em)).1
  have pay : ∀ x, countCharges D F x≤degreeAt Q.extraEdges x := by
    intro x
    exact inject_assigned_to_incident dnd F ThreadKey.double (fun e => ThreadKey.double.inj e)
      Q.extra sig x loops (by
        intro j jm h
        exact ⟨key jm,h.symm ▸ loc j jm⟩)
  have nc : ∀ x, R x=0 → countCharges D F x=0 := by
    intro x hx
    rw [countCharges_filter]
    have m : D.filter (fun j => x==F j)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t m
      obtain ⟨tm,xe⟩ := List.mem_filter.mp m
      have fp := (ResidueTwo.allocate_eligible D ends R t (eligible t tm)).2
      change 1≤R (F t) at fp
      rw [←beq_iff_eq.mp xe,hx] at fp
      omega
    simp [m]
  refine ⟨F,fun e h => (loc e h).elim (fun a => a.symm ▸ (endHi h).1)
    (fun a => a.symm ▸ (endHi h).2),fun e h => residue_touch.mp (loc e h),?_⟩
  intro x xm
  have min := minU x xm
  refine ⟨min,pay x,?_⟩
  intro sx
  have et := Q.degreeAdd x xm
  change degreeAt (edgeInsideList es A) x=degreeAt Q.simpleEdges x+degreeAt Q.extraEdges x at et
  have minD := Skeleton.high_min_three bm vn size exactE x xm
  refine ⟨by omega,?_ ,?_⟩
  · intro h
    exact nc x (by simp [R,residueRank,sx,h])
  · intro h
    have one : R x=1 := by simp [R,residueRank,sx,h]
    apply countCharges_le_one_of_unique dnd F x
    intro e em f fm ee ff
    exact ResidueTwo.allocate_low_once D ends R eligible (fun _ h => loops _ (key h))
      @serialBundle @dup @atMost em fm one ee ff

#print axioms countCharges_le_one_of_unique
#print axioms Skeleton.residue_allocate_from_serial
end Skeleton
end LowerPath
end LongCyclePartite
