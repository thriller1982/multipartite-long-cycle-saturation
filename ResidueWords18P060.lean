import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p11_21 : pGoal base e11 e21 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v7, v4, v13, v15, v17, v12, v11, v16, v14, v9, v10])
    (q:=[e2, e1, e0, e8, e4, e6, e26, e15, e17, e23, e14, e22, e16, e20, e12]) (by decide)

theorem p11_22 : pGoal base e11 e22 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v7, v4, v13, v16, v14, v9, v10, v15, v17, v12, v11])
    (q:=[e2, e1, e0, e8, e4, e6, e26, e18, e16, e20, e12, e21, e17, e23, e14]) (by decide)

theorem p11_23 : pGoal base e11 e23 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14]) (by decide)

theorem p11_24 : pGoal base e11 e24 :=
  pIndexed_sound base (p:=[v3, v12, v11, v10, v9, v14, v16, v13, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e25, e14, e13, e12, e20, e16, e18, e26, e3, e5, e7, e4, e10, e1, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
