import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p12_19 : pGoal base e12 e19 :=
  pIndexed_sound base (p:=[v9, v14, v16, v13, v4, v6, v8, v5, v7, v2, v3, v12, v11, v10, v15, v17])
    (q:=[e20, e16, e18, e26, e3, e5, e7, e4, e10, e2, e25, e14, e13, e21, e17]) (by decide)

theorem p12_20 : pGoal base e12 e20 :=
  pIndexed_sound base (p:=[v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v12, v11, v16, v14])
    (q:=[e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e23, e14, e22, e16]) (by decide)

theorem p12_21 : pGoal base e12 e21 :=
  pIndexed_sound base (p:=[v9, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v10])
    (q:=[e20, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e13]) (by decide)

theorem p12_22 : pGoal base e12 e22 :=
  pIndexed_sound base (p:=[v9, v14, v16, v13, v4, v6, v8, v5, v7, v2, v3, v12, v17, v15, v10, v11])
    (q:=[e20, e16, e18, e26, e3, e5, e7, e4, e10, e2, e25, e23, e17, e21, e13]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
