import ResidueCutCaps
import ResidueConcrete28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
open LongCyclePartite.ResidueThreeCut

def side (v : Fin 28) : Bool := decide (v.val<9)

def liftLeft (v : Fin 28) : Fin 10 :=
  if h : v.val+1<10 then ⟨v.val+1,h⟩ else ⟨0,by decide⟩

def liftRight (v : Fin 28) : Fin 20 :=
  if h : v.val-8<20 then ⟨v.val-8,h⟩ else ⟨0,by decide⟩

def links : List (Fin 28×Fin 28) := [(⟨0,by decide⟩,⟨9,by decide⟩),(⟨3,by decide⟩,⟨10,by decide⟩),(⟨4,by decide⟩,⟨11,by decide⟩)]

private theorem sideL {x : Fin 28} (h : side x=true) : x.val<9 := of_decide_eq_true h
private theorem sideR {x : Fin 28} (h : side x=false) : 9≤x.val := by
  have z : ¬x.val<9 := of_decide_eq_false h
  omega

private theorem liftL_val {x : Fin 28} (h : side x=true) : (liftLeft x).val=x.val+1 := by
  have lt : x.val+1<10 := by have l := sideL h; omega
  simp [liftLeft,lt]

private theorem liftR_val {x : Fin 28} : (liftRight x).val=x.val-8 := by
  have lt : x.val-8<20 := by have old := x.isLt; omega
  simp [liftRight,lt]

private theorem liftL_inj {x y : Fin 28} (xl : side x=true) (yl : side y=true)
    (e : liftLeft x=liftLeft y) : x=y := by
  have h := congrArg Fin.val e
  rw [liftL_val xl,liftL_val yl] at h
  exact Fin.ext (by omega)

private theorem liftR_inj {x y : Fin 28} (xr : side x=false) (yr : side y=false)
    (e : liftRight x=liftRight y) : x=y := by
  have h := congrArg Fin.val e
  rw [liftR_val,liftR_val] at h
  have xlo := sideR xr
  have ylo := sideR yr
  exact Fin.ext (by omega)

private theorem liftL_avoid {x : Fin 28} (xl : side x=true) : liftLeft x≠(0 : Fin 10) := by
  intro h
  have e := congrArg Fin.val h
  rw [liftL_val xl] at e
  have t : (0 : Fin 10).val=0 := rfl
  omega

private theorem liftR_avoid {x : Fin 28} (xr : side x=false) : liftRight x≠(0 : Fin 20) := by
  intro h
  have e := congrArg Fin.val h
  rw [liftR_val] at e
  have t : (0 : Fin 20).val=0 := rfl
  have lo := sideR xr
  omega

private def rightB (a b : Fin 20) : Bool := (fun a b => FlowerCertificates.adjacent 5 a.val b.val) a b

private def linkCheck (i : Fin 42) : Bool :=
  let a := (base.endpoints i).1
  let b := (base.endpoints i).2
  if side a then
    if side b then SparseTransfer.Petersen.adjB (liftLeft a) (liftLeft b)
    else links.contains (a,b)
  else
    if side b then links.contains (b,a)
    else rightB (liftRight a) (liftRight b)

private theorem link0 : (span (s:=42) 0 3).all linkCheck = true := by decide
private theorem link1 : (span (s:=42) 3 6).all linkCheck = true := by decide
private theorem link2 : (span (s:=42) 6 9).all linkCheck = true := by decide
private theorem link3 : (span (s:=42) 9 12).all linkCheck = true := by decide
private theorem link4 : (span (s:=42) 12 15).all linkCheck = true := by decide
private theorem link5 : (span (s:=42) 15 18).all linkCheck = true := by decide
private theorem link6 : (span (s:=42) 18 21).all linkCheck = true := by decide
private theorem link7 : (span (s:=42) 21 24).all linkCheck = true := by decide
private theorem link8 : (span (s:=42) 24 27).all linkCheck = true := by decide
private theorem link9 : (span (s:=42) 27 30).all linkCheck = true := by decide
private theorem link10 : (span (s:=42) 30 33).all linkCheck = true := by decide
private theorem link11 : (span (s:=42) 33 36).all linkCheck = true := by decide
private theorem link12 : (span (s:=42) 36 39).all linkCheck = true := by decide
private theorem link13 : (span (s:=42) 39 42).all linkCheck = true := by decide

private theorem linkVerified (i : Fin 42) : linkCheck i=true := by
  have h := i.isLt
  by_cases c0 : i.val < 3
  · exact List.all_eq_true.mp link0 i (span_mem (by omega) c0)
  by_cases c1 : i.val < 6
  · exact List.all_eq_true.mp link1 i (span_mem (by omega) c1)
  by_cases c2 : i.val < 9
  · exact List.all_eq_true.mp link2 i (span_mem (by omega) c2)
  by_cases c3 : i.val < 12
  · exact List.all_eq_true.mp link3 i (span_mem (by omega) c3)
  by_cases c4 : i.val < 15
  · exact List.all_eq_true.mp link4 i (span_mem (by omega) c4)
  by_cases c5 : i.val < 18
  · exact List.all_eq_true.mp link5 i (span_mem (by omega) c5)
  by_cases c6 : i.val < 21
  · exact List.all_eq_true.mp link6 i (span_mem (by omega) c6)
  by_cases c7 : i.val < 24
  · exact List.all_eq_true.mp link7 i (span_mem (by omega) c7)
  by_cases c8 : i.val < 27
  · exact List.all_eq_true.mp link8 i (span_mem (by omega) c8)
  by_cases c9 : i.val < 30
  · exact List.all_eq_true.mp link9 i (span_mem (by omega) c9)
  by_cases c10 : i.val < 33
  · exact List.all_eq_true.mp link10 i (span_mem (by omega) c10)
  by_cases c11 : i.val < 36
  · exact List.all_eq_true.mp link11 i (span_mem (by omega) c11)
  by_cases c12 : i.val < 39
  · exact List.all_eq_true.mp link12 i (span_mem (by omega) c12)
  exact List.all_eq_true.mp link13 i (span_mem (by omega) h)

private theorem rowCross {i : Fin 42}
    (h : side (base.endpoints i).1 ≠ side (base.endpoints i).2) :
    crossKey side (base.endpoints i)∈links := by
  have ok := linkVerified i
  cases e : side (base.endpoints i).1 <;> cases f : side (base.endpoints i).2 <;>
    simp_all [linkCheck,crossKey]

private theorem actualCross {a b : Fin 28} (e : oldAdj base a b) (h : side a≠side b) :
    crossKey side (a,b)∈links := by
  obtain ⟨i,_,m⟩ := e
  rcases m with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb] at h ⊢
    exact rowCross h
  · rw [ha,hb] at h ⊢
    rw [crossKey_agrees side h]
    exact rowCross h.symm

private theorem actualLeft {a b : Fin 28} (e : oldAdj base a b) (fa : side a=true) (fb : side b=true) :
    SparseTransfer.Petersen.adj (liftLeft a) (liftLeft b) := by
  obtain ⟨i,_,m⟩ := e
  have ok := linkVerified i
  rcases m with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha] at fa
    rw [hb] at fb
    rw [ha,hb]
    simpa [linkCheck,fa,fb,SparseTransfer.Petersen.adj] using ok
  · rw [ha] at fa
    rw [hb] at fb
    rw [ha,hb]
    apply SparseTransfer.Petersen.symm
    simpa [linkCheck,fa,fb,SparseTransfer.Petersen.adj] using ok

private theorem actualRight {a b : Fin 28} (e : oldAdj base a b) (fa : side a=false) (fb : side b=false) :
    FlowerBase.modelAdj 5 (liftRight a) (liftRight b) := by
  obtain ⟨i,_,m⟩ := e
  have ok := linkVerified i
  rcases m with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha] at fa
    rw [hb] at fb
    rw [ha,hb]
    simpa [linkCheck,fa,fb,rightB,FlowerBase.modelAdj] using ok
  · rw [ha] at fa
    rw [hb] at fb
    rw [ha,hb]
    apply FlowerBase.adjacent_model_symm
    simpa [linkCheck,fa,fb,rightB,FlowerBase.modelAdj] using ok

private def endsOK (e : Fin 28×Fin 28) : Bool :=
  side e.1 && !side e.2 && SparseTransfer.Petersen.adjB 0 (liftLeft e.1) && rightB 0 (liftRight e.2)

private theorem endsChecked : links.all endsOK=true := by decide

private theorem orientation (e : Fin 28×Fin 28) (em : e∈links) :
    side e.1=true ∧ side e.2=false := by
  have h := List.all_eq_true.mp endsChecked e em
  simp only [endsOK,Bool.and_eq_true,Bool.not_eq_true,and_assoc] at h
  exact ⟨h.1,by simpa using h.2.1⟩

private theorem portLeft {a b : Fin 28} (e : (a,b)∈links) :
    SparseTransfer.Petersen.adj 0 (liftLeft a) ∧ SparseTransfer.Petersen.adj (liftLeft a) 0 := by
  have h := List.all_eq_true.mp endsChecked (a,b) e
  simp only [endsOK,Bool.and_eq_true,and_assoc] at h
  exact ⟨h.2.2.1,SparseTransfer.Petersen.symm h.2.2.1⟩

private theorem portRight {a b : Fin 28} (e : (b,a)∈links) :
    FlowerBase.modelAdj 5 0 (liftRight a) ∧ FlowerBase.modelAdj 5 (liftRight a) 0 := by
  have h := List.all_eq_true.mp endsChecked (b,a) e
  simp only [endsOK,Bool.and_eq_true,and_assoc] at h
  have q : FlowerBase.modelAdj 5 0 (liftRight a) := h.2.2.2
  exact ⟨q,FlowerBase.adjacent_model_symm q⟩

def cap (b : Bool) : Nat := if b then 9 else 19

theorem base_forbids : ¬longCycle (oldAdj base) (28-1) := by
  apply model_cut_forbids (cap:=cap) (C:=links) (f:=side)
    (by intro a b e; obtain ⟨i,hi,he⟩ := e; rcases he with ⟨h,k⟩|⟨h,k⟩;
        · exact ⟨i,hi,Or.inr ⟨k,h⟩⟩
        · exact ⟨i,hi,Or.inl ⟨k,h⟩⟩)
    (by decide) orientation @actualCross
  · intro b; cases b <;> decide
  · intro b qs nd col
    cases b
    · exact side_bound_from_parent @liftR_inj @liftR_avoid nd col
    · exact side_bound_from_parent @liftL_inj @liftL_avoid nd col
  · intro b
    cases b
    · exact no_full_side_from_parent (by decide) @liftR_inj @liftR_avoid @actualRight
        @portRight (FlowerBase.CycleCut.raw_flower_non_hamilton (m:=5) (by decide) (by decide))
    · exact no_full_side_from_parent (by decide) @liftL_inj @liftL_avoid @actualLeft
        @portLeft SparseTransfer.Petersen.no_hamilton

#print axioms base_forbids
end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28



