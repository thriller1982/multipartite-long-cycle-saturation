import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p20_23 : pGoal base e20 e23 :=
  pIndexed_sound base (p:=[v9, v10, v11, v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3, v12])
    (q:=[e12, e13, e22, e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e2, e25]) (by decide)

theorem p20_24 : pGoal base e20 e24 :=
  pIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4, e10, e1, e0]) (by decide)

theorem p20_25 : pGoal base e20 e25 :=
  pIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem p20_26 : pGoal base e20 e26 :=
  pIndexed_sound base (p:=[v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e12, e13, e22, e18, e15, e17, e23, e25, e2, e1, e0, e8, e7, e5, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
