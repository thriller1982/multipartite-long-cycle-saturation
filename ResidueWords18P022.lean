import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p3_17 : pGoal base e3 e17 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v15])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e12, e13, e14, e23, e19, e16, e18, e15]) (by decide)

theorem p3_18 : pGoal base e3 e18 :=
  pIndexed_sound base (p:=[v4, v13, v15, v17, v14, v9, v0, v1, v2, v7, v5, v8, v3, v12, v11, v16])
    (q:=[e26, e15, e17, e19, e20, e24, e0, e1, e10, e4, e7, e11, e25, e14, e22]) (by decide)

theorem p3_19 : pGoal base e3 e19 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v14, v16, v13, v15, v10, v11, v12, v17])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e20, e16, e18, e15, e21, e13, e14, e23]) (by decide)

theorem p3_20 : pGoal base e3 e20 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v2, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e6, e4, e7, e5, e9, e1, e2, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
