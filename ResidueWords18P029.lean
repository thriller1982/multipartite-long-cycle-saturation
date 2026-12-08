import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p4_23 : pGoal base e4 e23 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v1, v0, v9, v10, v15, v17, v14, v16, v11, v12])
    (q:=[e7, e5, e3, e6, e10, e1, e0, e24, e12, e21, e17, e19, e16, e22, e14]) (by decide)

theorem p4_24 : pGoal base e4 e24 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1, v0])
    (q:=[e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1, e0]) (by decide)

theorem p4_25 : pGoal base e4 e25 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3])
    (q:=[e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2]) (by decide)

theorem p4_26 : pGoal base e4 e26 :=
  pIndexed_sound base (p:=[v5, v8, v6, v1, v0, v9, v10, v11, v16, v14, v17, v12, v3, v2, v7, v4])
    (q:=[e7, e5, e9, e0, e24, e12, e13, e22, e16, e19, e23, e25, e2, e10, e6]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
