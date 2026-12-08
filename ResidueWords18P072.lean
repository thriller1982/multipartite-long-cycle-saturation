import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p15_19 : pGoal base e15 e19 :=
  pIndexed_sound base (p:=[v13, v16, v14, v9, v0, v1, v2, v7, v5, v8, v3, v12, v11, v10, v15, v17])
    (q:=[e18, e16, e20, e24, e0, e1, e10, e4, e7, e11, e25, e14, e13, e21, e17]) (by decide)

theorem p15_20 : pGoal base e15 e20 :=
  pIndexed_sound base (p:=[v13, v16, v14, v17, v15, v10, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9])
    (q:=[e18, e16, e19, e17, e21, e13, e14, e25, e2, e1, e9, e3, e6, e4, e8, e24]) (by decide)

theorem p15_21 : pGoal base e15 e21 :=
  pIndexed_sound base (p:=[v13, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v15])
    (q:=[e18, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23, e17]) (by decide)

theorem p15_22 : pGoal base e15 e22 :=
  pIndexed_sound base (p:=[v13, v16, v14, v17, v15, v10, v9, v0, v1, v2, v7, v5, v8, v3, v12, v11])
    (q:=[e18, e16, e19, e17, e21, e12, e24, e0, e1, e10, e4, e7, e11, e25, e14]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
