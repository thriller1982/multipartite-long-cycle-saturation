import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p10_20 : pGoal base e10 e20 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

theorem p10_21 : pGoal base e10 e21 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

theorem p10_22 : pGoal base e10 e22 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem p10_23 : pGoal base e10 e23 :=
  pIndexed_sound base (p:=[v2, v1, v0, v9, v10, v11, v16, v14, v17, v15, v13, v4, v6, v8, v3, v12])
    (q:=[e1, e0, e24, e12, e13, e22, e16, e19, e17, e15, e26, e3, e5, e11, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
