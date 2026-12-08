import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p11_25 : pGoal base e11 e25 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14]) (by decide)

theorem p11_26 : pGoal base e11 e26 :=
  pIndexed_sound base (p:=[v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v1, v2, v7, v5, v8, v6, v4])
    (q:=[e25, e14, e13, e21, e15, e18, e16, e20, e24, e0, e1, e10, e4, e7, e5, e3]) (by decide)

theorem p12_13 : pGoal base e12 e13 :=
  pIndexed_sound base (p:=[v9, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v15, v10])
    (q:=[e20, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23, e17, e21]) (by decide)

theorem p12_14 : pGoal base e12 e14 :=
  pIndexed_sound base (p:=[v9, v14, v16, v13, v4, v6, v8, v5, v7, v2, v3, v12, v17, v15, v10, v11])
    (q:=[e20, e16, e18, e26, e3, e5, e7, e4, e10, e2, e25, e23, e17, e21, e13]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
