import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p6_10 : pGoal base e6 e10 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1]) (by decide)

theorem p6_11 : pGoal base e6 e11 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2]) (by decide)

theorem p6_12 : pGoal base e6 e12 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24]) (by decide)

theorem p6_13 : pGoal base e6 e13 :=
  pIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9, v10])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
