import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p0_17 : pGoal base e0 e17 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v6, v8, v3, v12, v17, v14, v9, v10, v11, v16, v13, v15])
    (q:=[e8, e4, e6, e3, e5, e11, e25, e23, e19, e20, e12, e13, e22, e18, e15]) (by decide)

theorem p0_18 : pGoal base e0 e18 :=
  pIndexed_sound base (p:=[v0, v5, v7, v2, v1, v6, v4, v13, v15, v17, v12, v11, v10, v9, v14, v16])
    (q:=[e8, e4, e10, e1, e9, e3, e26, e15, e17, e23, e14, e13, e12, e20, e16]) (by decide)

theorem p0_19 : pGoal base e0 e19 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v9, v14, v16, v13, v15, v17])
    (q:=[e8, e4, e6, e3, e5, e11, e25, e14, e13, e12, e20, e16, e18, e15, e17]) (by decide)

theorem p0_20 : pGoal base e0 e20 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v6, v1, v2, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e8, e4, e6, e3, e9, e1, e2, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
