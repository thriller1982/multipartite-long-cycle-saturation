import EvenEdges

namespace LongCyclePartite
namespace EvenHost
open OneChord (bzero bone zero_ne_one)

def v2Count (h k n : Nat) : Nat := k*n - (2*h+1) + h*h + 2*h

def omegaCoreSize {k n : Nat} (G : HostSubgraph k n) (ell : Nat) : Prop :=
  ∃ vs : List (Vertex k n), vs.Nodup ∧ vs.length = ell-1 ∧
    ∀ x, x ∈ vs ↔ Nonleaf G x

theorem not_omega_core_size {h k n : Nat} (P : Params h k n) :
    ¬omegaCoreSize (graph P) (2*h+2) := by
  rintro ⟨vs,nd,len,complete⟩
  have b := EdgeLists.subLength (core_nd P) nd
    (fun {_} hm => (complete _).mpr ((nonleaf_iff_core P).mpr hm))
  rw [core_length P] at b
  omega

theorem count_matches_v2 {h k n : Nat} (P : Params h k n) :
    (edges P).length = v2Count h k n ∧ (edges P).length+1 = k*n + h*h := by
  have enough : 2*h+2 ≤ k*n := by
    have kn := Nat.mul_le_mul P.hk P.hn
    omega
  have count := counted P
  simp only [Nat.mul_add] at count
  unfold v2Count
  omega

theorem even_family (h k n : Nat) (hp : 2 ≤ h) (hk : 3 ≤ k)
    (hl : k ≤ h+2) (hn : h+1 ≤ n) :
    ∃ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n))
      (vs : List (Vertex k n)),
      saturated G (2*h+2) ∧ ExactEdges G es ∧
      es.length = v2Count h k n ∧ es.length + 1 = k*n+h*h ∧
      vs.Nodup ∧ vs.length = 2*h+2 ∧
      (∀ x, x ∈ vs ↔ Nonleaf G x) ∧ ¬omegaCoreSize G (2*h+2) := by
  let P : Params h k n := ⟨hk,hl,hn,hp⟩
  exact ⟨graph P,edges P,coreVerts P,even_saturated P,edges_exact P,
    (count_matches_v2 P).1,(count_matches_v2 P).2,core_nd P,core_length P,
    fun x => (nonleaf_iff_core (x:=x) P).symm,not_omega_core_size P⟩

theorem equality_does_not_force_omega (h k n : Nat) (hp : 2 ≤ h) (hk : 3 ≤ k)
    (hl : k ≤ h+2) (hn : h+1 ≤ n) :
    ¬(∀ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n)),
      saturated G (2*h+2) → ExactEdges G es →
      es.length = v2Count h k n → omegaCoreSize G (2*h+2)) := by
  rintro hall
  obtain ⟨G,es,vs,sat,ex,eq,_,_,_,_,out⟩ := even_family h k n hp hk hl hn
  exact out (hall G es sat ex eq)

theorem even_v2_conjunction_fails (h k n : Nat) (hp : 2 ≤ h) (hk : 3 ≤ k)
    (hl : k ≤ h+2) (hn : h+1 ≤ n) :
    ¬((∀ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n)),
         saturated G (2*h+2) → ExactEdges G es → v2Count h k n ≤ es.length) ∧
       (∀ (G : HostSubgraph k n) (es : List (Vertex k n × Vertex k n)),
         saturated G (2*h+2) → ExactEdges G es →
         (∀ (H : HostSubgraph k n) (fs : List (Vertex k n × Vertex k n)),
           saturated H (2*h+2) → ExactEdges H fs → es.length ≤ fs.length) →
         omegaCoreSize G (2*h+2))) := by
  rintro ⟨lower,classify⟩
  apply equality_does_not_force_omega h k n hp hk hl hn
  intro G es sat ex cnt
  apply classify G es sat ex
  intro H fs hsat hex
  rw [cnt]
  exact lower H fs hsat hex

theorem chord_core_hits_shorter_threshold {h : Nat} (hp : 2 ≤ h) :
    longCycle (OneChord.R h) (2*h+1) := by
  let e : Fin (h+2) := ⟨2, by omega⟩
  have e0 : bzero h ≠ e := by
    intro eq
    have v := congrArg Fin.val eq
    change 0 = 2 at v
    omega
  have e1 : bone h ≠ e := by
    intro eq
    have v := congrArg Fin.val eq
    change 1 = 2 at v
    omega
  obtain ⟨p,nd,ch,hx,hy,len,_⟩ :=
    OneChord.alternating_avoiding (by omega) _ _ e (zero_ne_one h) e0 e1
  refine ⟨p,.inr (bzero h),.inr (bone h),nd,?_,hx,hy,OneChord.symm OneChord.rstep,
    by omega,by omega⟩
  simpa using chain_map id (R:=OneChord.R h) (fun v => Or.inl v) p ch

#print axioms count_matches_v2
#print axioms even_family
#print axioms equality_does_not_force_omega
#print axioms even_v2_conjunction_fails
#print axioms chord_core_hits_shorter_threshold

end EvenHost
end LongCyclePartite