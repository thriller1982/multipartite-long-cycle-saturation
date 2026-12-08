import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p8_17 : pGoal base e8 e17 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v6, v4, v13, v16, v11, v12, v17, v14, v9, v10, v15])
    (q:=[e0, e1, e2, e11, e5, e3, e26, e18, e22, e14, e23, e19, e20, e12, e21]) (by decide)

theorem p8_18 : pGoal base e8 e18 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v6, v4, v13, v15, v17, v12, v11, v10, v9, v14, v16])
    (q:=[e0, e1, e2, e11, e5, e3, e26, e15, e17, e23, e14, e13, e12, e20, e16]) (by decide)

theorem p8_19 : pGoal base e8 e19 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v6, v4, v13, v15, v10, v9, v14, v16, v11, v12, v17])
    (q:=[e0, e1, e2, e11, e5, e3, e26, e15, e21, e12, e20, e16, e22, e14, e23]) (by decide)

theorem p8_20 : pGoal base e8 e20 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
