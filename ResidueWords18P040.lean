import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p6_26 : pGoal base e6 e26 :=
  pIndexed_sound base (p:=[v7, v5, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v1, v6, v4])
    (q:=[e4, e7, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24, e0, e9, e3]) (by decide)

theorem p7_8 : pGoal base e7 e8 :=
  pIndexed_sound base (p:=[v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v7, v5])
    (q:=[e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e10, e4]) (by decide)

theorem p7_9 : pGoal base e7 e9 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v9, v10, v11, v16, v14, v17, v12, v3, v2, v1])
    (q:=[e5, e3, e6, e4, e8, e24, e12, e13, e22, e16, e19, e23, e25, e2, e1]) (by decide)

theorem p7_10 : pGoal base e7 e10 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2])
    (q:=[e5, e3, e6, e4, e8, e24, e12, e13, e22, e18, e15, e17, e23, e25, e2]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
