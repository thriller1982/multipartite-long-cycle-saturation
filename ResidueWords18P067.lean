import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p13_22 : pGoal base e13 e22 :=
  pIndexed_sound base (p:=[v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11])
    (q:=[e12, e20, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14]) (by decide)

theorem p13_23 : pGoal base e13 e23 :=
  pIndexed_sound base (p:=[v10, v9, v0, v1, v2, v3, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12])
    (q:=[e12, e24, e0, e1, e2, e11, e5, e3, e26, e15, e17, e19, e16, e22, e14]) (by decide)

theorem p13_24 : pGoal base e13 e24 :=
  pIndexed_sound base (p:=[v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

theorem p13_25 : pGoal base e13 e25 :=
  pIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3])
    (q:=[e12, e20, e16, e22, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e2]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
