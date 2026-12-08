import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p6_14 : pGoal base e6 e14 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v12, v3, v2, v1, v0, v9, v10, v11])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e23, e25, e2, e1, e0, e24, e12, e13]) (by decide)

theorem p6_15 : pGoal base e6 e15 :=
  pIndexed_sound base (p:=[v7, v5, v8, v3, v12, v11, v10, v15, v17, v14, v9, v0, v1, v6, v4, v13])
    (q:=[e4, e7, e11, e25, e14, e13, e21, e17, e19, e20, e24, e0, e9, e3, e26]) (by decide)

theorem p6_16 : pGoal base e6 e16 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v10, v9, v0, v1, v2, v3, v12, v17, v14])
    (q:=[e4, e7, e5, e3, e26, e15, e21, e12, e24, e0, e1, e2, e25, e23, e19]) (by decide)

theorem p6_17 : pGoal base e6 e17 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v16, v14, v17, v12, v3, v2, v1, v0, v9, v10, v15])
    (q:=[e4, e7, e5, e3, e26, e18, e16, e19, e23, e25, e2, e1, e0, e24, e12, e21]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
