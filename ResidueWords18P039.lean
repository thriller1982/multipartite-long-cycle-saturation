import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p6_22 : pGoal base e6 e22 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v9, v0, v1, v2, v3, v12, v11])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e20, e24, e0, e1, e2, e25, e14]) (by decide)

theorem p6_23 : pGoal base e6 e23 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3, v12])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2, e25]) (by decide)

theorem p6_24 : pGoal base e6 e24 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0]) (by decide)

theorem p6_25 : pGoal base e6 e25 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
