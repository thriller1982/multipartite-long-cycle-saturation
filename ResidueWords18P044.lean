import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p7_23 : pGoal base e7 e23 :=
  pIndexed_sound base (p:=[v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3, v12])
    (q:=[e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2, e25]) (by decide)

theorem p7_24 : pGoal base e7 e24 :=
  pIndexed_sound base (p:=[v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v7, v5, v0])
    (q:=[e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e10, e4, e8]) (by decide)

theorem p7_25 : pGoal base e7 e25 :=
  pIndexed_sound base (p:=[v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v5, v7, v2, v3])
    (q:=[e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e8, e4, e10, e2]) (by decide)

theorem p7_26 : pGoal base e7 e26 :=
  pIndexed_sound base (p:=[v8, v6, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v7, v4])
    (q:=[e5, e9, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e2, e10, e6]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
