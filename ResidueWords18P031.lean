import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p5_10 : pGoal base e5 e10 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v1, v2])
    (q:=[e3, e6, e4, e7, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24, e0, e1]) (by decide)

theorem p5_11 : pGoal base e5 e11 :=
  pIndexed_sound base (p:=[v6, v4, v7, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v5, v8])
    (q:=[e3, e6, e10, e2, e25, e14, e13, e21, e15, e18, e16, e20, e24, e8, e7]) (by decide)

theorem p5_12 : pGoal base e5 e12 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9])
    (q:=[e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e21, e15, e18, e16, e20]) (by decide)

theorem p5_13 : pGoal base e5 e13 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v14, v16, v11, v12, v17, v15, v10])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e20, e16, e22, e14, e23, e17, e21]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
