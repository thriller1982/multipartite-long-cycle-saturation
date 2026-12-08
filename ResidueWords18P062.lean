import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p12_15 : pGoal base e12 e15 :=
  pIndexed_sound base (p:=[v9, v14, v16, v11, v10, v15, v17, v12, v3, v2, v1, v0, v5, v7, v4, v13])
    (q:=[e20, e16, e22, e13, e21, e17, e23, e25, e2, e1, e0, e8, e4, e6, e26]) (by decide)

theorem p12_16 : pGoal base e12 e16 :=
  pIndexed_sound base (p:=[v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v10, v11, v12, v17, v14])
    (q:=[e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e21, e13, e14, e23, e19]) (by decide)

theorem p12_17 : pGoal base e12 e17 :=
  pIndexed_sound base (p:=[v9, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v10, v15])
    (q:=[e20, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e13, e21]) (by decide)

theorem p12_18 : pGoal base e12 e18 :=
  pIndexed_sound base (p:=[v9, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v16])
    (q:=[e20, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e22]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
