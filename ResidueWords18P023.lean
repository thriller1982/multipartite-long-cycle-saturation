import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p3_21 : pGoal base e3 e21 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v14, v16, v13, v15, v17, v12, v11, v10])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e20, e16, e18, e15, e17, e23, e14, e13]) (by decide)

theorem p3_22 : pGoal base e3 e22 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v10, v15, v13, v16, v14, v17, v12, v11])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e12, e21, e15, e18, e16, e19, e23, e14]) (by decide)

theorem p3_23 : pGoal base e3 e23 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v15, v17, v14, v16, v11, v12])
    (q:=[e6, e4, e7, e11, e2, e1, e0, e24, e12, e21, e17, e19, e16, e22, e14]) (by decide)

theorem p3_24 : pGoal base e3 e24 :=
  pIndexed_sound base (p:=[v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v7, v5, v8, v6, v1, v0])
    (q:=[e26, e15, e17, e19, e16, e22, e14, e25, e2, e10, e4, e7, e5, e9, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
