import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p13_14 : pGoal base e13 e14 :=
  pIndexed_sound base (p:=[v10, v9, v14, v17, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v16, v11])
    (q:=[e12, e20, e19, e23, e25, e2, e1, e0, e8, e7, e5, e3, e26, e18, e22]) (by decide)

theorem p13_15 : pGoal base e13 e15 :=
  pIndexed_sound base (p:=[v10, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13])
    (q:=[e21, e17, e19, e16, e22, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26]) (by decide)

theorem p13_16 : pGoal base e13 e16 :=
  pIndexed_sound base (p:=[v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v16, v11, v12, v17, v14])
    (q:=[e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e18, e22, e14, e23, e19]) (by decide)

theorem p13_17 : pGoal base e13 e17 :=
  pIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v15])
    (q:=[e12, e20, e16, e22, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26, e15]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
