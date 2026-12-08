import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p2_8 : pGoal base e2 e8 :=
  pIndexed_sound base (p:=[v2, v1, v6, v4, v7, v5, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0])
    (q:=[e1, e9, e3, e6, e4, e7, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24]) (by decide)

theorem p2_9 : pGoal base e2 e9 :=
  pIndexed_sound base (p:=[v2, v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1])
    (q:=[e10, e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0]) (by decide)

theorem p2_10 : pGoal base e2 e10 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v8, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7])
    (q:=[e1, e0, e8, e7, e11, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6]) (by decide)

theorem p2_11 : pGoal base e2 e11 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3])
    (q:=[e1, e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
