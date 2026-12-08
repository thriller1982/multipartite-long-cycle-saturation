import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p4_11 : pGoal base e4 e11 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v1, v0, v9, v10, v11, v16, v14, v17, v12, v3])
    (q:=[e7, e5, e3, e6, e10, e1, e0, e24, e12, e13, e22, e16, e19, e23, e25]) (by decide)

theorem p4_12 : pGoal base e4 e12 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9])
    (q:=[e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24]) (by decide)

theorem p4_13 : pGoal base e4 e13 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v1, v0, v9, v14, v16, v11, v12, v17, v15, v10])
    (q:=[e7, e5, e3, e6, e10, e1, e0, e24, e20, e16, e22, e14, e23, e17, e21]) (by decide)

theorem p4_14 : pGoal base e4 e14 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e7, e5, e3, e6, e10, e2, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
