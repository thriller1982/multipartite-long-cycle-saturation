import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p0_9 : pGoal base e0 e9 :=
  pIndexed_sound base (p:=[v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1])
    (q:=[e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1]) (by decide)

theorem p0_10 : pGoal base e0 e10 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v13, v15, v17, v14, v16, v11, v12, v3, v8, v6, v1, v2])
    (q:=[e8, e4, e6, e26, e15, e17, e19, e16, e22, e14, e25, e11, e5, e9, e1]) (by decide)

theorem p0_11 : pGoal base e0 e11 :=
  pIndexed_sound base (p:=[v0, v5, v7, v2, v1, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3])
    (q:=[e8, e4, e10, e1, e9, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25]) (by decide)

theorem p0_12 : pGoal base e0 e12 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v6, v1, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9])
    (q:=[e8, e4, e6, e3, e9, e1, e2, e25, e14, e13, e21, e15, e18, e16, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
