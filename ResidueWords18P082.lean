import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p19_25 : pGoal base e19 e25 :=
  pIndexed_sound base (p:=[v17, v12, v11, v10, v9, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e23, e14, e13, e12, e20, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem p19_26 : pGoal base e19 e26 :=
  pIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v7, v4])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e1, e0, e8, e4, e6]) (by decide)

theorem p20_21 : pGoal base e20 e21 :=
  pIndexed_sound base (p:=[v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10])
    (q:=[e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13]) (by decide)

theorem p20_22 : pGoal base e20 e22 :=
  pIndexed_sound base (p:=[v9, v10, v15, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v3, v12, v11])
    (q:=[e12, e21, e17, e19, e16, e18, e26, e3, e5, e7, e4, e10, e2, e25, e14]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
