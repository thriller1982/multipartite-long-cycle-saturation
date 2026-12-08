import ResidueCover18P00
import ResidueCover18P01
import ResidueCover18P02
import ResidueCover18P03
import ResidueCover18P04
import ResidueCover18P05
import ResidueCover18P06
import ResidueCover18P07
import ResidueCover18P08
import ResidueCover18P09
import ResidueCover18P10
import ResidueCover18P11
import ResidueCover18P12
import ResidueCover18P13
import ResidueCover18P14
import ResidueCover18P15
import ResidueCover18P16
import ResidueCover18P17
import ResidueCover18P18
import ResidueCover18P19
import ResidueCover18P20
import ResidueCover18P21
import ResidueCover18P22
import ResidueCover18P23
import ResidueCover18P24
import ResidueCover18P25

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem allP (i j : Fin 27) (low : i.val<j.val) : pGoal base i j := by
  have ilo : i.val < 26 := by
    have h := j.isLt
    omega
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 := by
    have hi := i.isLt
    omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : i = e0 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP0 j (by exact low)
  · have eq : i = e1 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP1 j (by exact low)
  · have eq : i = e2 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP2 j (by exact low)
  · have eq : i = e3 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP3 j (by exact low)
  · have eq : i = e4 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP4 j (by exact low)
  · have eq : i = e5 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP5 j (by exact low)
  · have eq : i = e6 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP6 j (by exact low)
  · have eq : i = e7 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP7 j (by exact low)
  · have eq : i = e8 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP8 j (by exact low)
  · have eq : i = e9 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP9 j (by exact low)
  · have eq : i = e10 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP10 j (by exact low)
  · have eq : i = e11 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP11 j (by exact low)
  · have eq : i = e12 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP12 j (by exact low)
  · have eq : i = e13 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP13 j (by exact low)
  · have eq : i = e14 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP14 j (by exact low)
  · have eq : i = e15 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP15 j (by exact low)
  · have eq : i = e16 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP16 j (by exact low)
  · have eq : i = e17 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP17 j (by exact low)
  · have eq : i = e18 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP18 j (by exact low)
  · have eq : i = e19 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP19 j (by exact low)
  · have eq : i = e20 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP20 j (by exact low)
  · have eq : i = e21 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP21 j (by exact low)
  · have eq : i = e22 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP22 j (by exact low)
  · have eq : i = e23 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP23 j (by exact low)
  · have eq : i = e24 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP24 j (by exact low)
  · have eq : i = e25 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP25 j (by exact low)

#print axioms allP
end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
