import ResidueIndexedBase
import ResidueFixed18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

def codeIndex (k : Nat) : Nat :=
  (if k < 98 then (if k < 43 then (if k < 20 then (if k < 5 then 0 else (if k < 9 then 8 else 24)) else (if k < 24 then 1 else (if k < 39 then 9 else 2))) else (if k < 78 then (if k < 62 then 10 else (if k < 66 then 11 else 25)) else (if k < 85 then (if k < 79 then 3 else 6) else (if k < 97 then 26 else 4)))) else (if k < 214 then (if k < 176 then (if k < 116 then 7 else (if k < 172 then 5 else 12)) else (if k < 195 then (if k < 191 then 20 else 13) else (if k < 210 then 21 else 14))) else (if k < 250 then (if k < 233 then 22 else (if k < 249 then 23 else 15)) else (if k < 269 then (if k < 268 then 18 else 16) else (if k < 287 then 19 else 17)))))

def inverse (e : Fin 18 × Fin 18) : Nat := codeIndex (e.1.val*18+e.2.val)

private theorem block0 : (span (s:=27) 0 3).all (rowOK Fixed18.table inverse) = true := by decide
private theorem block1 : (span (s:=27) 3 6).all (rowOK Fixed18.table inverse) = true := by decide
private theorem block2 : (span (s:=27) 6 9).all (rowOK Fixed18.table inverse) = true := by decide
private theorem block3 : (span (s:=27) 9 12).all (rowOK Fixed18.table inverse) = true := by decide
private theorem block4 : (span (s:=27) 12 15).all (rowOK Fixed18.table inverse) = true := by decide
private theorem block5 : (span (s:=27) 15 18).all (rowOK Fixed18.table inverse) = true := by decide
private theorem block6 : (span (s:=27) 18 21).all (rowOK Fixed18.table inverse) = true := by decide
private theorem block7 : (span (s:=27) 21 24).all (rowOK Fixed18.table inverse) = true := by decide
private theorem block8 : (span (s:=27) 24 27).all (rowOK Fixed18.table inverse) = true := by decide

theorem checkedRows (i : Fin 27) : rowOK Fixed18.table inverse i = true := by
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
  exact rowOK_of_span block8 (by omega) h

def base : Base 18 27 :=
  baseOfRows (by decide) (by decide) Fixed18.table inverse checkedRows

#print axioms base
end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

