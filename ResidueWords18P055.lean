import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p10_16 : pGoal base e10 e16 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v17, v14])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e18, e15, e17, e19]) (by decide)

theorem p10_17 : pGoal base e10 e17 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v9, v14, v16, v13, v15])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e12, e20, e16, e18, e15]) (by decide)

theorem p10_18 : pGoal base e10 e18 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v15, v17, v14, v16])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e21, e17, e19, e16]) (by decide)

theorem p10_19 : pGoal base e10 e19 :=
  pIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v9, v14, v16, v13, v15, v17])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e12, e20, e16, e18, e15, e17]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
