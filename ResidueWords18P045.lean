import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p8_9 : pGoal base e8 e9 :=
  pIndexed_sound base (p:=[v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v1])
    (q:=[e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4, e10, e1]) (by decide)

theorem p8_10 : pGoal base e8 e10 :=
  pIndexed_sound base (p:=[v0, v1, v6, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2])
    (q:=[e0, e9, e5, e7, e4, e6, e26, e15, e17, e19, e16, e22, e14, e25, e2]) (by decide)

theorem p8_11 : pGoal base e8 e11 :=
  pIndexed_sound base (p:=[v0, v1, v2, v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3])
    (q:=[e0, e1, e10, e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25]) (by decide)

theorem p8_12 : pGoal base e8 e12 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v12, v11, v16, v14, v9])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e23, e14, e22, e16, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
