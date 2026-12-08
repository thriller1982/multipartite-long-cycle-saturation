import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p21_26 : pGoal base e21 e26 :=
  pIndexed_sound base (p:=[v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem p22_23 : pGoal base e22 e23 :=
  pIndexed_sound base (p:=[v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12])
    (q:=[e13, e12, e20, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25]) (by decide)

theorem p22_24 : pGoal base e22 e24 :=
  pIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

theorem p22_25 : pGoal base e22 e25 :=
  pIndexed_sound base (p:=[v11, v12, v17, v15, v13, v16, v14, v9, v0, v1, v2, v7, v4, v6, v8, v3])
    (q:=[e14, e23, e17, e15, e18, e16, e20, e24, e0, e1, e10, e6, e3, e5, e11]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
