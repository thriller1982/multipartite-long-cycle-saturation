import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p16_17 : pGoal base e16 e17 :=
  pIndexed_sound base (p:=[v14, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15])
    (q:=[e19, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15]) (by decide)

theorem p16_18 : pGoal base e16 e18 :=
  pIndexed_sound base (p:=[v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v16])
    (q:=[e19, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e22]) (by decide)

theorem p16_19 : pGoal base e16 e19 :=
  pIndexed_sound base (p:=[v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17])
    (q:=[e20, e12, e13, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26, e15, e17]) (by decide)

theorem p16_20 : pGoal base e16 e20 :=
  pIndexed_sound base (p:=[v14, v17, v15, v13, v16, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9])
    (q:=[e19, e17, e15, e18, e22, e14, e25, e2, e1, e9, e3, e6, e4, e8, e24]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
