import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p0_1 : pGoal base e0 e1 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v6, v1])
    (q:=[e8, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e5, e9]) (by decide)

theorem p0_2 : pGoal base e0 e2 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v13, v15, v17, v14, v16, v11, v12, v3, v8, v6, v1, v2])
    (q:=[e8, e4, e6, e26, e15, e17, e19, e16, e22, e14, e25, e11, e5, e9, e1]) (by decide)

theorem p0_3 : pGoal base e0 e3 :=
  pIndexed_sound base (p:=[v0, v5, v7, v2, v1, v6, v8, v3, v12, v11, v10, v9, v14, v16, v13, v4])
    (q:=[e8, e4, e10, e1, e9, e5, e11, e25, e14, e13, e12, e20, e16, e18, e26]) (by decide)

theorem p0_4 : pGoal base e0 e4 :=
  pIndexed_sound base (p:=[v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v1, v2, v3, v8, v5])
    (q:=[e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e9, e1, e2, e11, e7]) (by decide)

theorem negativeP : pIndexed base e0 e1 [v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v6, v1]
    [e1, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e5, e9] = false := by decide
#print axioms negativeP

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
