import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p0_5 : pGoal base e0 e5 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1, v6])
    (q:=[e8, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1, e9]) (by decide)

theorem p0_6 : pGoal base e0 e6 :=
  pIndexed_sound base (p:=[v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v7])
    (q:=[e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e10]) (by decide)

theorem p0_7 : pGoal base e0 e7 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v6, v8])
    (q:=[e8, e4, e6, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e9, e5]) (by decide)

theorem p0_8 : pGoal base e0 e8 :=
  pIndexed_sound base (p:=[v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v3, v2, v7, v5])
    (q:=[e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e11, e2, e10, e4]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
