import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p10_12 : pGoal base e10 e12 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e21, e15, e18, e16, e20]) (by decide)

theorem p10_13 : pGoal base e10 e13 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v14, v17, v15, v10])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e16, e19, e17, e21]) (by decide)

theorem p10_14 : pGoal base e10 e14 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem p10_15 : pGoal base e10 e15 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v9, v14, v16, v13])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e12, e20, e16, e18]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
