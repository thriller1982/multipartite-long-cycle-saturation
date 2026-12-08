import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p8_21 : pGoal base e8 e21 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v6, v4, v13, v15, v17, v12, v11, v16, v14, v9, v10])
    (q:=[e0, e1, e2, e11, e5, e3, e26, e15, e17, e23, e14, e22, e16, e20, e12]) (by decide)

theorem p8_22 : pGoal base e8 e22 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v6, v4, v13, v16, v14, v9, v10, v15, v17, v12, v11])
    (q:=[e0, e1, e2, e11, e5, e3, e26, e18, e16, e20, e12, e21, e17, e23, e14]) (by decide)

theorem p8_23 : pGoal base e8 e23 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14]) (by decide)

theorem p8_24 : pGoal base e8 e24 :=
  pIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
