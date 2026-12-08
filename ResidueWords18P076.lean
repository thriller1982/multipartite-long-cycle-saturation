import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p16_25 : pGoal base e16 e25 :=
  pIndexed_sound base (p:=[v14, v17, v15, v13, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3])
    (q:=[e19, e17, e15, e18, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11]) (by decide)

theorem p16_26 : pGoal base e16 e26 :=
  pIndexed_sound base (p:=[v14, v17, v15, v13, v16, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4])
    (q:=[e19, e17, e15, e18, e22, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6]) (by decide)

theorem p17_18 : pGoal base e17 e18 :=
  pIndexed_sound base (p:=[v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16])
    (q:=[e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16]) (by decide)

theorem p17_19 : pGoal base e17 e19 :=
  pIndexed_sound base (p:=[v15, v13, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17])
    (q:=[e15, e18, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
