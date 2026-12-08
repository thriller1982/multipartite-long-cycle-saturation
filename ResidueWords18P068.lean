import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p13_26 : pGoal base e13 e26 :=
  pIndexed_sound base (p:=[v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem p14_15 : pGoal base e14 e15 :=
  pIndexed_sound base (p:=[v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v14, v16, v13])
    (q:=[e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23, e19, e16, e18]) (by decide)

theorem p14_16 : pGoal base e14 e16 :=
  pIndexed_sound base (p:=[v11, v16, v13, v15, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v14])
    (q:=[e22, e18, e15, e17, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e20]) (by decide)

theorem p14_17 : pGoal base e14 e17 :=
  pIndexed_sound base (p:=[v11, v10, v9, v14, v17, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v15])
    (q:=[e13, e12, e20, e19, e23, e25, e2, e1, e0, e8, e7, e5, e3, e26, e15]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
