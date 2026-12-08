import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p14_18 : pGoal base e14 e18 :=
  pIndexed_sound base (p:=[v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16])
    (q:=[e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16]) (by decide)

theorem p14_19 : pGoal base e14 e19 :=
  pIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17])
    (q:=[e13, e12, e20, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23]) (by decide)

theorem p14_20 : pGoal base e14 e20 :=
  pIndexed_sound base (p:=[v11, v10, v15, v13, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9])
    (q:=[e13, e21, e15, e18, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24]) (by decide)

theorem p14_21 : pGoal base e14 e21 :=
  pIndexed_sound base (p:=[v11, v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10])
    (q:=[e22, e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
