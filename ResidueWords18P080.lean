import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p18_24 : pGoal base e18 e24 :=
  pIndexed_sound base (p:=[v16, v14, v17, v12, v11, v10, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e16, e19, e23, e14, e13, e21, e15, e26, e3, e5, e7, e4, e10, e1, e0]) (by decide)

theorem p18_25 : pGoal base e18 e25 :=
  pIndexed_sound base (p:=[v16, v14, v17, v12, v11, v10, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e16, e19, e23, e14, e13, e21, e15, e26, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem p18_26 : pGoal base e18 e26 :=
  pIndexed_sound base (p:=[v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10, v15, v13])
    (q:=[e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e12, e21, e15]) (by decide)

theorem p19_20 : pGoal base e19 e20 :=
  pIndexed_sound base (p:=[v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v16, v14])
    (q:=[e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e22, e16]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
