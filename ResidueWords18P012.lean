import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p1_24 : pGoal base e1 e24 :=
  pIndexed_sound base (p:=[v1, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v7, v5, v0])
    (q:=[e9, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e10, e4, e8]) (by decide)

theorem p1_25 : pGoal base e1 e25 :=
  pIndexed_sound base (p:=[v1, v0, v9, v10, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3])
    (q:=[e0, e24, e12, e13, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e2]) (by decide)

theorem p1_26 : pGoal base e1 e26 :=
  pIndexed_sound base (p:=[v1, v0, v9, v10, v11, v16, v14, v17, v12, v3, v2, v7, v5, v8, v6, v4])
    (q:=[e0, e24, e12, e13, e22, e16, e19, e23, e25, e2, e10, e4, e7, e5, e3]) (by decide)

theorem p2_3 : pGoal base e2 e3 :=
  pIndexed_sound base (p:=[v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8, v5, v7, v4])
    (q:=[e1, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11, e7, e4, e6]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
