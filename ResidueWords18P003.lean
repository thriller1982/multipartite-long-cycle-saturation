import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p0_13 : pGoal base e0 e13 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e8, e4, e6, e3, e5, e11, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

theorem p0_14 : pGoal base e0 e14 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem p0_15 : pGoal base e0 e15 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v6, v1, v2, v3, v12, v11, v10, v15, v17, v14, v16, v13])
    (q:=[e8, e4, e6, e3, e9, e1, e2, e25, e14, e13, e21, e17, e19, e16, e18]) (by decide)

theorem p0_16 : pGoal base e0 e16 :=
  pIndexed_sound base (p:=[v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v11, v10, v9, v14])
    (q:=[e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e22, e13, e12, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
