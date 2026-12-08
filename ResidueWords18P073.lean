import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p15_23 : pGoal base e15 e23 :=
  pIndexed_sound base (p:=[v13, v16, v14, v17, v15, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12])
    (q:=[e18, e16, e19, e17, e21, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25]) (by decide)

theorem p15_24 : pGoal base e15 e24 :=
  pIndexed_sound base (p:=[v13, v16, v14, v17, v15, v10, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e18, e16, e19, e17, e21, e13, e14, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

theorem p15_25 : pGoal base e15 e25 :=
  pIndexed_sound base (p:=[v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3])
    (q:=[e18, e16, e19, e23, e14, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11]) (by decide)

theorem p15_26 : pGoal base e15 e26 :=
  pIndexed_sound base (p:=[v13, v16, v14, v17, v15, v10, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e18, e16, e19, e17, e21, e13, e14, e25, e2, e1, e0, e8, e7, e5, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
