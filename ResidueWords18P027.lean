import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p4_15 : pGoal base e4 e15 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13])
    (q:=[e7, e5, e3, e6, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18]) (by decide)

theorem p4_16 : pGoal base e4 e16 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v14])
    (q:=[e7, e5, e3, e6, e10, e1, e0, e24, e12, e13, e22, e18, e15, e17, e19]) (by decide)

theorem p4_17 : pGoal base e4 e17 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v15])
    (q:=[e7, e5, e3, e6, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e15]) (by decide)

theorem p4_18 : pGoal base e4 e18 :=
  pIndexed_sound base (p:=[v5, v8, v6, v4, v13, v15, v17, v14, v9, v0, v1, v2, v3, v12, v11, v16])
    (q:=[e7, e5, e3, e26, e15, e17, e19, e20, e24, e0, e1, e2, e25, e14, e22]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
