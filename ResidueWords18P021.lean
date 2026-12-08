import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p3_13 : pGoal base e3 e13 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v14, v17, v12, v11, v16, v13, v15, v10])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e20, e19, e23, e14, e22, e18, e15, e21]) (by decide)

theorem p3_14 : pGoal base e3 e14 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v2, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e6, e4, e7, e5, e9, e1, e2, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem p3_15 : pGoal base e3 e15 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v2, v3, v12, v11, v10, v15, v17, v14, v16, v13])
    (q:=[e6, e4, e7, e5, e9, e1, e2, e25, e14, e13, e21, e17, e19, e16, e18]) (by decide)

theorem p3_16 : pGoal base e3 e16 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v10, v15, v13, v16, v11, v12, v17, v14])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e12, e21, e15, e18, e22, e14, e23, e19]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
