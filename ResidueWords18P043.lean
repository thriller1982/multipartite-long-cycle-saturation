import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p7_19 : pGoal base e7 e19 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v9, v14, v16, v13, v15, v17])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e12, e20, e16, e18, e15, e17]) (by decide)

theorem p7_20 : pGoal base e7 e20 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

theorem p7_21 : pGoal base e7 e21 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

theorem p7_22 : pGoal base e7 e22 :=
  pIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
