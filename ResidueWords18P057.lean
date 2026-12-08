import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p10_24 : pGoal base e10 e24 :=
  pIndexed_sound base (p:=[v2, v1, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v5, v0])
    (q:=[e1, e9, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e7, e8]) (by decide)

theorem p10_25 : pGoal base e10 e25 :=
  pIndexed_sound base (p:=[v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v7, v5, v8, v3])
    (q:=[e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e6, e4, e7, e11]) (by decide)

theorem p10_26 : pGoal base e10 e26 :=
  pIndexed_sound base (p:=[v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8, v5, v7, v4])
    (q:=[e1, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11, e7, e4, e6]) (by decide)

theorem p11_12 : pGoal base e11 e12 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v12, v11, v16, v14, v9])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e26, e15, e17, e23, e14, e22, e16, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
