import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p13_18 : pGoal base e13 e18 :=
  pIndexed_sound base (p:=[v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3, v12, v11, v16])
    (q:=[e12, e20, e19, e17, e15, e26, e3, e5, e7, e4, e10, e2, e25, e14, e22]) (by decide)

theorem p13_19 : pGoal base e13 e19 :=
  pIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v3, v2, v1, v0, v5, v7, v4, v13, v15, v17])
    (q:=[e12, e20, e16, e22, e14, e25, e2, e1, e0, e8, e4, e6, e26, e15, e17]) (by decide)

theorem p13_20 : pGoal base e13 e20 :=
  pIndexed_sound base (p:=[v10, v15, v13, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9])
    (q:=[e21, e15, e18, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24]) (by decide)

theorem p13_21 : pGoal base e13 e21 :=
  pIndexed_sound base (p:=[v10, v9, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v15])
    (q:=[e12, e20, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23, e17]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
