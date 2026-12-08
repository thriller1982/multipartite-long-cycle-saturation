import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p14_26 : pGoal base e14 e26 :=
  pIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v0, v5, v7, v4])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e0, e8, e4, e6]) (by decide)

theorem p15_16 : pGoal base e15 e16 :=
  pIndexed_sound base (p:=[v13, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v14])
    (q:=[e18, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23, e19]) (by decide)

theorem p15_17 : pGoal base e15 e17 :=
  pIndexed_sound base (p:=[v13, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10, v15])
    (q:=[e18, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e12, e21]) (by decide)

theorem p15_18 : pGoal base e15 e18 :=
  pIndexed_sound base (p:=[v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16])
    (q:=[e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
