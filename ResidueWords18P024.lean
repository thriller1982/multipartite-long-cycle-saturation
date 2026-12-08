import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p3_25 : pGoal base e3 e25 :=
  pIndexed_sound base (p:=[v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v7, v5, v8, v3])
    (q:=[e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e10, e4, e7, e11]) (by decide)

theorem p3_26 : pGoal base e3 e26 :=
  pIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13])
    (q:=[e6, e4, e7, e5, e9, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15]) (by decide)

theorem p4_5 : pGoal base e4 e5 :=
  pIndexed_sound base (p:=[v5, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6])
    (q:=[e7, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3]) (by decide)

theorem p4_6 : pGoal base e4 e6 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v7])
    (q:=[e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e10]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
