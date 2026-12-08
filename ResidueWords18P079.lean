import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p18_20 : pGoal base e18 e20 :=
  pIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3, v12, v11, v10, v9])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e2, e25, e14, e13, e12]) (by decide)

theorem p18_21 : pGoal base e18 e21 :=
  pIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v10])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e13]) (by decide)

theorem p18_22 : pGoal base e18 e22 :=
  pIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13]) (by decide)

theorem p18_23 : pGoal base e18 e23 :=
  pIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e14]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
