import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p11_13 : pGoal base e11 e13 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v7, v4, v13, v15, v17, v12, v11, v16, v14, v9, v10])
    (q:=[e2, e1, e0, e8, e4, e6, e26, e15, e17, e23, e14, e22, e16, e20, e12]) (by decide)

theorem p11_14 : pGoal base e11 e14 :=
  pIndexed_sound base (p:=[v3, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11])
    (q:=[e25, e23, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13]) (by decide)

theorem p11_15 : pGoal base e11 e15 :=
  pIndexed_sound base (p:=[v3, v2, v1, v6, v4, v7, v5, v0, v9, v10, v11, v12, v17, v14, v16, v13])
    (q:=[e2, e1, e9, e3, e6, e4, e8, e24, e12, e13, e14, e23, e19, e16, e18]) (by decide)

theorem p11_16 : pGoal base e11 e16 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v7, v4, v13, v16, v11, v12, v17, v15, v10, v9, v14])
    (q:=[e2, e1, e0, e8, e4, e6, e26, e18, e22, e14, e23, e17, e21, e12, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
