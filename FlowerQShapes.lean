import FlowerQLocal

namespace LongCyclePartite.FlowerBase
open FlowerCertificates (q_scaled_path q_finite_coverage qM qOld qEdge expectedQ qPairKey testQ expected expected_contains)

def qSame (md : Fin 3) : Bool := md.val==0
def qVcol (md : Fin 3) (g : Nat) : Nat := if md.val=2 then 2+g else 1
def qEcol (md : Fin 3) (g : Nat) : Nat := if md.val=1 then 2+g else 1
def qLeft (md : Fin 3) (v : Fin 4) (e : Fin 6) : LocalMark := if md.val=2 then .edge e else .point v
def qRight (md : Fin 3) (v : Fin 4) (e : Fin 6) : LocalMark := if md.val=2 then .point v else .edge e
def qMiss (md : Fin 3) (v : Fin 4) (e : Fin 6) (g : Nat) : Nat :=
  if touches (qVcol md g) (qEcol md g) v e then 1 else 0

private theorem mode_cases (md : Fin 3) : md=0 ∨ md=1 ∨ md=2 := by
  have x := md.isLt
  have h : md.val=0 ∨ md.val=1 ∨ md.val=2 := by omega
  rcases h with e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Fin.ext e))

theorem qMiss_compressed (md : Fin 3) (v : Fin 4) (e : Fin 6) (g : Nat) :
    qMiss md v e (compressed g)=qMiss md v e g := by
  have use (f : Nat) : touches (2+f) 1 v e ↔ f=0 ∧ e.val≥3 ∧ v.val=e.val-2 := by
    unfold touches
    by_cases sp : e.val<3
    · simp [sp]; omega
    · simp [sp]
      omega
  have fail (f : Nat) : ¬touches 1 (2+f) v e := by
    unfold touches
    by_cases sp : e.val<3 <;> simp [sp] <;> omega
  rcases mode_cases md with rfl|rfl|rfl
  · rfl
  · have eq (x : Nat) : qMiss 1 v e x=0 := if_neg (fail x)
    rw [eq,eq]
  · have eq (x : Nat) : qMiss 2 v e x=(if x=0 ∧ e.val≥3 ∧ v.val=e.val-2 then 1 else 0) := by
      unfold qMiss qVcol qEcol
      change (if touches (2+x) 1 v e then 1 else 0) = _
      by_cases h : touches (2+x) 1 v e
      · rw [if_pos h,if_pos ((use x).mp h)]
      · rw [if_neg h,if_neg (fun a => h ((use x).mpr a))]
    rw [eq,eq]
    by_cases h : g=0 ∧ e.val≥3 ∧ v.val=e.val-2
    · have h' : compressed g=0 ∧ e.val≥3 ∧ v.val=e.val-2 := ⟨compressed_nonzero.mpr h.1,h.2⟩
      rw [if_pos h',if_pos h]
    · have h' : ¬(compressed g=0 ∧ e.val≥3 ∧ v.val=e.val-2) :=
        fun q => h ⟨compressed_nonzero.mp q.1,q.2⟩
      rw [if_neg h',if_neg h]

theorem finite_q_shape (md : Fin 3) (g c : Nat) (ok : goodShape (qSame md) g c)
    (v : Fin 4) (e : Fin 6) (g7 : g≤7) (c7 : c≤7) :
    shapeWitness (qSame md) g c ok (qLeft md v e) (qRight md v e) (qMiss md v e g) := by
  have adm : if qSame md then g=0 ∧ 3≤c ∧ c%2=1 else g≤7 ∧ g+c≥2 ∧ (g+c)%2=0 := by
    generalize hb : qSame md=z at *
    have m := ok.2.1
    have odd := ok.2.2.1
    cases z
    · simp [shapeSize] at m odd ⊢
      omega
    · have ge := ok.2.2.2 rfl
      simp [shapeSize,ge] at m odd ⊢
      omega
  have cv : expectedQ md.val=expected (qSame md) := by
    unfold expectedQ expected qSame
    by_cases x : md.val=0 <;> simp [x]
  obtain ⟨rs,key,valid⟩ := q_finite_coverage md v e
  have there : (g,c)∈rs.map qPairKey := by
    rw [key,cv]
    exact expected_contains ⟨ok.1,c7⟩ adm
  obtain ⟨r,rr,gc⟩ := List.mem_map.mp there
  have mg : r.middle=g := congrArg Prod.fst gc
  have tc : r.tail=c := congrArg Prod.snd gc
  have test : testQ md.val v.val e.val r=true := List.all_eq_true.mp valid r rr
  have out := q_scaled_path test
  have ss : qM md.val r=shapeSize (qSame md) g c := by
    unfold shapeSize qSame qM
    by_cases x : md.val=0 <;> simp [x,mg,tc]
  have xv : qOld md.val v.val r=4*qVcol md g+v.val := by simp [qOld,qVcol,mg]
  have xe : qEdge md.val e.val r=FlowerCertificates.markedEdge (shapeSize (qSame md) g c) (qEcol md g) e.val := by
    simp [qEdge,qEcol,mg,ss]
  simp only [ss,xv,xe] at out
  have f := shape_first_lt ok
  have s := shape_second_lt ok
  rcases mode_cases md with rfl|rfl|rfl
  · exact finite_q_local ok.2.1 f s v e out
  · exact finite_q_local ok.2.1 f s v e out
  · exact q_local_swap v e (finite_q_local ok.2.1 s f v e out)

theorem normalized_q (md : Fin 3) (g c : Nat) (ok : goodShape (qSame md) g c)
    (v : Fin 4) (e : Fin 6) :
    shapeWitness (qSame md) g c ok (qLeft md v e) (qRight md v e) (qMiss md v e g) := by
  have used := compact_reduction (qLeft md v e) (qRight md v e) (qSame md) (qMiss md v e)
    (fun g => by unfold qMiss; split <;> omega)
    (fun g c h sG sC => finite_q_shape md g c h v e sG sC) g c ok
  rw [qMiss_compressed] at used
  exact used

#print axioms normalized_q
end LongCyclePartite.FlowerBase
