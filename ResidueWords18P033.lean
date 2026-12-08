import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p5_18 : pGoal base e5 e18 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16]) (by decide)

theorem p5_19 : pGoal base e5 e19 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e22, e18, e15, e17]) (by decide)

theorem p5_20 : pGoal base e5 e20 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e3, e6, e4, e8, e0, e1, e2, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

theorem p5_21 : pGoal base e5 e21 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v14, v16, v13, v15, v17, v12, v11, v10])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e20, e16, e18, e15, e17, e23, e14, e13]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
