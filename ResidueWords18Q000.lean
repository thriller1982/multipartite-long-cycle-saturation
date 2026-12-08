import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q0_0 : qGoal base v0 e0 :=
  qIndexed_sound base (p:=[v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v6, v1])
    (q:=[e8, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e5, e9]) (by decide)

theorem q0_1 : qGoal base v0 e1 :=
  qIndexed_sound base (p:=[v0, v1, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v5, v7, v2])
    (q:=[e0, e9, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e7, e4, e10]) (by decide)

theorem q0_2 : qGoal base v0 e2 :=
  qIndexed_sound base (p:=[v0, v1, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v5, v7, v2])
    (q:=[e0, e9, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e7, e4, e10]) (by decide)

theorem q0_3 : qGoal base v0 e3 :=
  qIndexed_sound base (p:=[v0, v1, v6, v8, v5, v7, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4])
    (q:=[e0, e9, e5, e7, e4, e10, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26]) (by decide)

theorem negativeQ : qIndexed base v0 e0 [v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v6, v1]
    [e0, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e5, e9] = false := by decide
#print axioms negativeQ

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
