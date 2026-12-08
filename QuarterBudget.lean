import Init
namespace LongCyclePartite
namespace QuarterBudget

theorem colored_shortcut_budget {branch serial parallel simpleRank rank longChains : Nat}
    (rk : rank = simpleRank+parallel)
    (handshake : branch+2 ≤ 2*simpleRank)
    (charged : longChains+2*serial ≤ 4*parallel) :
    2*(branch+serial)+longChains+4 ≤ 4*rank := by omega

theorem universal_excess {ell branch serial parallel simpleRank rank longChains : Nat}
    (rk : rank = simpleRank+parallel)
    (handshake : branch+2 ≤ 2*simpleRank)
    (charged : longChains+2*serial ≤ 4*parallel)
    (witness : ell ≤ 2*(branch+serial)+longChains) :
    (ell+3)/4+1 ≤ rank := by omega

theorem even_case_defects {s c rank nHigh d nBranch nSerial parallel coreRank : Nat}
    (rank_upper : rank ≤ s+c+1)
    (rk : rank = coreRank+parallel)
    (branch : nBranch+2 ≤ 2*coreRank)
    (N : nHigh = nBranch+nSerial)
    (charge : d+2*nSerial ≤ 4*parallel)
    (witness : 4*s ≤ 2*nHigh+d)
    (refined : d ≤ 3*(4*parallel-2*nSerial-d)) :
    d ≤ 12*c ∧ 2*rank-2-nHigh ≤ 8*c :=
  by omega

theorem even_equality_forces_tight {s b t m r d beta : Nat}
    (hRank : beta = r+m)
    (hBudget : beta ≤ s+1)
    (hHigh : b+2 ≤ 2*r)
    (hCharge : d+2*t ≤ 4*m)
    (hWitness : 4*s ≤ 2*(b+t)+d) :
    beta=s+1 ∧ b+2=2*r ∧ d+2*t=4*m ∧ 4*s=2*(b+t)+d := by
  omega

#print axioms colored_shortcut_budget
#print axioms universal_excess
#print axioms even_case_defects
#print axioms even_equality_forces_tight
end QuarterBudget
end LongCyclePartite