import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p6_18 : pGoal base e6 e18 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v9, v0, v1, v2, v3, v12, v11, v16])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e20, e24, e0, e1, e2, e25, e14, e22]) (by decide)

theorem p6_19 : pGoal base e6 e19 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v10, v11, v16, v14, v9, v0, v1, v2, v3, v12, v17])
    (q:=[e4, e7, e5, e3, e26, e15, e21, e13, e22, e16, e20, e24, e0, e1, e2, e25, e23]) (by decide)

theorem p6_20 : pGoal base e6 e20 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24]) (by decide)

theorem p6_21 : pGoal base e6 e21 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9, v10])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
