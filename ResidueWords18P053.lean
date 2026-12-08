import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p9_24 : pGoal base e9 e24 :=
  pIndexed_sound base (p:=[v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v0])
    (q:=[e1, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e7, e8]) (by decide)

theorem p9_25 : pGoal base e9 e25 :=
  pIndexed_sound base (p:=[v1, v0, v9, v10, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3])
    (q:=[e0, e24, e12, e13, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e2]) (by decide)

theorem p9_26 : pGoal base e9 e26 :=
  pIndexed_sound base (p:=[v1, v0, v9, v10, v11, v16, v14, v17, v12, v3, v2, v7, v5, v8, v6, v4])
    (q:=[e0, e24, e12, e13, e22, e16, e19, e23, e25, e2, e10, e4, e7, e5, e3]) (by decide)

theorem p10_11 : pGoal base e10 e11 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3])
    (q:=[e1, e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
