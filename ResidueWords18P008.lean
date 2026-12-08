import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p1_8 : pGoal base e1 e8 :=
  pIndexed_sound base (p:=[v1, v6, v4, v7, v5, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0])
    (q:=[e9, e3, e6, e4, e7, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24]) (by decide)

theorem p1_9 : pGoal base e1 e9 :=
  pIndexed_sound base (p:=[v1, v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v6])
    (q:=[e0, e8, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e5]) (by decide)

theorem p1_10 : pGoal base e1 e10 :=
  pIndexed_sound base (p:=[v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2])
    (q:=[e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2]) (by decide)

theorem p1_11 : pGoal base e1 e11 :=
  pIndexed_sound base (p:=[v1, v0, v9, v10, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3])
    (q:=[e0, e24, e12, e13, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e2]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
