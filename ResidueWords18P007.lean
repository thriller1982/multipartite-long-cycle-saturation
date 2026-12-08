import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p1_4 : pGoal base e1 e4 :=
  pIndexed_sound base (p:=[v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v7, v2, v3, v8, v5])
    (q:=[e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e6, e10, e2, e11, e7]) (by decide)

theorem p1_5 : pGoal base e1 e5 :=
  pIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6])
    (q:=[e0, e8, e4, e10, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3]) (by decide)

theorem p1_6 : pGoal base e1 e6 :=
  pIndexed_sound base (p:=[v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v7])
    (q:=[e0, e8, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e10]) (by decide)

theorem p1_7 : pGoal base e1 e7 :=
  pIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v12, v11, v10, v9, v14, v16, v13, v4, v6, v8])
    (q:=[e0, e8, e4, e10, e2, e25, e14, e13, e12, e20, e16, e18, e26, e3, e5]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
