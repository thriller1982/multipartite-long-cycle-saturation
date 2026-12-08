import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p22_26 : pGoal base e22 e26 :=
  pIndexed_sound base (p:=[v11, v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v0, v5, v7, v4])
    (q:=[e13, e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e0, e8, e4, e6]) (by decide)

theorem p23_24 : pGoal base e23 e24 :=
  pIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0]) (by decide)

theorem p23_25 : pGoal base e23 e25 :=
  pIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem p23_26 : pGoal base e23 e26 :=
  pIndexed_sound base (p:=[v12, v11, v10, v15, v13, v16, v14, v9, v0, v1, v2, v3, v8, v5, v7, v4])
    (q:=[e14, e13, e21, e15, e18, e16, e20, e24, e0, e1, e2, e11, e7, e4, e6]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
