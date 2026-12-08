import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p2_4 : pGoal base e2 e4 :=
  pIndexed_sound base (p:=[v2, v7, v4, v6, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v5])
    (q:=[e10, e6, e3, e5, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24, e8]) (by decide)

theorem p2_5 : pGoal base e2 e5 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v8, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6])
    (q:=[e1, e0, e8, e7, e11, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3]) (by decide)

theorem p2_6 : pGoal base e2 e6 :=
  pIndexed_sound base (p:=[v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7])
    (q:=[e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4]) (by decide)

theorem p2_7 : pGoal base e2 e7 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8])
    (q:=[e1, e0, e8, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
