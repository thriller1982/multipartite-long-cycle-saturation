import ResidueIndexedBase
import ResidueFixed28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

def codeIndex (k : Nat) : Nat :=
  (if k < 349 then (if k < 119 then (if k < 59 then (if k < 9 then (if k < 5 then 0 else 8) else (if k < 30 then 39 else (if k < 34 then 1 else 9))) else (if k < 92 then (if k < 63 then 2 else 10) else (if k < 94 then 11 else (if k < 118 then 40 else 3)))) else (if k < 265 then (if k < 147 then (if k < 123 then 6 else 41) else (if k < 148 then 4 else (if k < 176 then 7 else 5))) else (if k < 307 then (if k < 277 then 12 else (if k < 294 then 36 else 13)) else (if k < 323 then 38 else (if k < 334 then 14 else 37))))) else (if k < 526 then (if k < 439 then (if k < 351 then (if k < 350 then 15 else 16) else (if k < 381 then 17 else (if k < 410 then 18 else 19))) else (if k < 466 then (if k < 465 then 20 else 21) else (if k < 467 then 22 else (if k < 497 then 23 else 24)))) else (if k < 613 then (if k < 581 then (if k < 555 then 25 else 26) else (if k < 582 then 27 else (if k < 583 then 28 else 29))) else (if k < 697 then (if k < 642 then 30 else (if k < 671 then 31 else 32)) else (if k < 698 then 33 else (if k < 699 then 34 else 35))))))

def inverse (e : Fin 28 × Fin 28) : Nat := codeIndex (e.1.val*28+e.2.val)

private theorem block0 : (span (s:=42) 0 3).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block1 : (span (s:=42) 3 6).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block2 : (span (s:=42) 6 9).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block3 : (span (s:=42) 9 12).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block4 : (span (s:=42) 12 15).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block5 : (span (s:=42) 15 18).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block6 : (span (s:=42) 18 21).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block7 : (span (s:=42) 21 24).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block8 : (span (s:=42) 24 27).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block9 : (span (s:=42) 27 30).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block10 : (span (s:=42) 30 33).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block11 : (span (s:=42) 33 36).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block12 : (span (s:=42) 36 39).all (rowOK Fixed28.table inverse) = true := by decide
private theorem block13 : (span (s:=42) 39 42).all (rowOK Fixed28.table inverse) = true := by decide

theorem checkedRows (i : Fin 42) : rowOK Fixed28.table inverse i = true := by
  have h := i.isLt
  by_cases c0 : i.val < 3
  · exact rowOK_of_span block0 (by omega) c0
  by_cases c1 : i.val < 6
  · exact rowOK_of_span block1 (by omega) c1
  by_cases c2 : i.val < 9
  · exact rowOK_of_span block2 (by omega) c2
  by_cases c3 : i.val < 12
  · exact rowOK_of_span block3 (by omega) c3
  by_cases c4 : i.val < 15
  · exact rowOK_of_span block4 (by omega) c4
  by_cases c5 : i.val < 18
  · exact rowOK_of_span block5 (by omega) c5
  by_cases c6 : i.val < 21
  · exact rowOK_of_span block6 (by omega) c6
  by_cases c7 : i.val < 24
  · exact rowOK_of_span block7 (by omega) c7
  by_cases c8 : i.val < 27
  · exact rowOK_of_span block8 (by omega) c8
  by_cases c9 : i.val < 30
  · exact rowOK_of_span block9 (by omega) c9
  by_cases c10 : i.val < 33
  · exact rowOK_of_span block10 (by omega) c10
  by_cases c11 : i.val < 36
  · exact rowOK_of_span block11 (by omega) c11
  by_cases c12 : i.val < 39
  · exact rowOK_of_span block12 (by omega) c12
  exact rowOK_of_span block13 (by omega) h

def base : Base 28 42 :=
  baseOfRows (by decide) (by decide) Fixed28.table inverse checkedRows

#print axioms base
end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

