import ResidueCover28P00
import ResidueCover28P01
import ResidueCover28P02
import ResidueCover28P03
import ResidueCover28P04
import ResidueCover28P05
import ResidueCover28P06
import ResidueCover28P07
import ResidueCover28P08
import ResidueCover28P09
import ResidueCover28P10
import ResidueCover28P11
import ResidueCover28P12
import ResidueCover28P13
import ResidueCover28P14
import ResidueCover28P15
import ResidueCover28P16
import ResidueCover28P17
import ResidueCover28P18
import ResidueCover28P19
import ResidueCover28P20
import ResidueCover28P21
import ResidueCover28P22
import ResidueCover28P23
import ResidueCover28P24
import ResidueCover28P25
import ResidueCover28P26
import ResidueCover28P27
import ResidueCover28P28
import ResidueCover28P29
import ResidueCover28P30
import ResidueCover28P31
import ResidueCover28P32
import ResidueCover28P33
import ResidueCover28P34
import ResidueCover28P35
import ResidueCover28P36
import ResidueCover28P37
import ResidueCover28P38
import ResidueCover28P39
import ResidueCover28P40

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

private theorem coverPBlock0 (i j : Fin 42) (low : i.val < j.val)
    (_lo : 0 ≤ i.val) (hi : i.val < 4) : pGoal base i j := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e0 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP0 j low
  · have eq : i = e1 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP1 j low
  · have eq : i = e2 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP2 j low
  · have eq : i = e3 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP3 j low

private theorem coverPBlock1 (i j : Fin 42) (low : i.val < j.val)
    (lo : 4 ≤ i.val) (hi : i.val < 8) : pGoal base i j := by
  have cases : i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e4 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP4 j low
  · have eq : i = e5 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP5 j low
  · have eq : i = e6 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP6 j low
  · have eq : i = e7 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP7 j low

private theorem coverPBlock2 (i j : Fin 42) (low : i.val < j.val)
    (lo : 8 ≤ i.val) (hi : i.val < 12) : pGoal base i j := by
  have cases : i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e8 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP8 j low
  · have eq : i = e9 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP9 j low
  · have eq : i = e10 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP10 j low
  · have eq : i = e11 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP11 j low

private theorem coverPBlock3 (i j : Fin 42) (low : i.val < j.val)
    (lo : 12 ≤ i.val) (hi : i.val < 16) : pGoal base i j := by
  have cases : i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e12 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP12 j low
  · have eq : i = e13 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP13 j low
  · have eq : i = e14 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP14 j low
  · have eq : i = e15 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP15 j low

private theorem coverPBlock4 (i j : Fin 42) (low : i.val < j.val)
    (lo : 16 ≤ i.val) (hi : i.val < 20) : pGoal base i j := by
  have cases : i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e16 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP16 j low
  · have eq : i = e17 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP17 j low
  · have eq : i = e18 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP18 j low
  · have eq : i = e19 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP19 j low

private theorem coverPBlock5 (i j : Fin 42) (low : i.val < j.val)
    (lo : 20 ≤ i.val) (hi : i.val < 24) : pGoal base i j := by
  have cases : i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e20 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP20 j low
  · have eq : i = e21 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP21 j low
  · have eq : i = e22 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP22 j low
  · have eq : i = e23 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP23 j low

private theorem coverPBlock6 (i j : Fin 42) (low : i.val < j.val)
    (lo : 24 ≤ i.val) (hi : i.val < 28) : pGoal base i j := by
  have cases : i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e24 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP24 j low
  · have eq : i = e25 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP25 j low
  · have eq : i = e26 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP26 j low
  · have eq : i = e27 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP27 j low

private theorem coverPBlock7 (i j : Fin 42) (low : i.val < j.val)
    (lo : 28 ≤ i.val) (hi : i.val < 32) : pGoal base i j := by
  have cases : i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e28 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP28 j low
  · have eq : i = e29 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP29 j low
  · have eq : i = e30 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP30 j low
  · have eq : i = e31 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP31 j low

private theorem coverPBlock8 (i j : Fin 42) (low : i.val < j.val)
    (lo : 32 ≤ i.val) (hi : i.val < 36) : pGoal base i j := by
  have cases : i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e32 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP32 j low
  · have eq : i = e33 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP33 j low
  · have eq : i = e34 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP34 j low
  · have eq : i = e35 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP35 j low

private theorem coverPBlock9 (i j : Fin 42) (low : i.val < j.val)
    (lo : 36 ≤ i.val) (hi : i.val < 40) : pGoal base i j := by
  have cases : i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 := by omega
  rcases cases with h|h|h|h
  · have eq : i = e36 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP36 j low
  · have eq : i = e37 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP37 j low
  · have eq : i = e38 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP38 j low
  · have eq : i = e39 := Fin.ext h
    rw [eq] at low ⊢
    exact coverP39 j low

private theorem coverPBlock10 (i j : Fin 42) (low : i.val < j.val)
    (lo : 40 ≤ i.val) (hi : i.val < 41) : pGoal base i j := by
  have cases : i.val = 40 := by omega
  have eq : i = e40 := Fin.ext cases
  rw [eq] at low ⊢
  exact coverP40 j low

theorem allP (i j : Fin 42) (low : i.val < j.val) : pGoal base i j := by
  have last : i.val < 41 := by have hj := j.isLt; omega
  by_cases h0 : i.val < 4
  · exact coverPBlock0 i j low (by omega) h0
  by_cases h1 : i.val < 8
  · exact coverPBlock1 i j low (by omega) h1
  by_cases h2 : i.val < 12
  · exact coverPBlock2 i j low (by omega) h2
  by_cases h3 : i.val < 16
  · exact coverPBlock3 i j low (by omega) h3
  by_cases h4 : i.val < 20
  · exact coverPBlock4 i j low (by omega) h4
  by_cases h5 : i.val < 24
  · exact coverPBlock5 i j low (by omega) h5
  by_cases h6 : i.val < 28
  · exact coverPBlock6 i j low (by omega) h6
  by_cases h7 : i.val < 32
  · exact coverPBlock7 i j low (by omega) h7
  by_cases h8 : i.val < 36
  · exact coverPBlock8 i j low (by omega) h8
  by_cases h9 : i.val < 40
  · exact coverPBlock9 i j low (by omega) h9
  exact coverPBlock10 i j low (by omega) last

#print axioms allP
end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
