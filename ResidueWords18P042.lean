import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p7_15 : pGoal base e7 e15 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v9, v14, v16, v13])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e12, e20, e16, e18]) (by decide)

theorem p7_16 : pGoal base e7 e16 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v16, v13, v15, v17, v14])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e22, e18, e15, e17, e19]) (by decide)

theorem p7_17 : pGoal base e7 e17 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v9, v14, v16, v13, v15])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e12, e20, e16, e18, e15]) (by decide)

theorem p7_18 : pGoal base e7 e18 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v15, v17, v14, v16])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e21, e17, e19, e16]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
