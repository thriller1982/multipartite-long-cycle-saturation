import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p17_24 : pGoal base e17 e24 :=
  pIndexed_sound base (p:=[v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e15, e18, e16, e20, e12, e13, e14, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

theorem p17_25 : pGoal base e17 e25 :=
  pIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v7, v5, v8, v3])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e1, e10, e4, e7, e11]) (by decide)

theorem p17_26 : pGoal base e17 e26 :=
  pIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v6, v4])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e1, e2, e11, e5, e3]) (by decide)

theorem p18_19 : pGoal base e18 e19 :=
  pIndexed_sound base (p:=[v16, v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v7, v4, v13, v15, v17])
    (q:=[e16, e20, e12, e13, e14, e25, e2, e1, e0, e8, e4, e6, e26, e15, e17]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
