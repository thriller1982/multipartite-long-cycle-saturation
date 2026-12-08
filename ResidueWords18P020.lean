import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p3_9 : pGoal base e3 e9 :=
  pIndexed_sound base (p:=[v4, v7, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8, v6])
    (q:=[e6, e10, e1, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11, e5]) (by decide)

theorem p3_10 : pGoal base e3 e10 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v10, v11, v16, v14, v17, v12, v3, v2])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e12, e13, e22, e16, e19, e23, e25, e2]) (by decide)

theorem p3_11 : pGoal base e3 e11 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25]) (by decide)

theorem p3_12 : pGoal base e3 e12 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9])
    (q:=[e6, e4, e7, e5, e9, e1, e2, e25, e14, e13, e21, e15, e18, e16, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
