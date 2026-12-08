import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem p5_14 : pGoal base e5 e14 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v15, v17, v14, v16, v11])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e21, e17, e19, e16, e22]) (by decide)

theorem p5_15 : pGoal base e5 e15 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18]) (by decide)

theorem p5_16 : pGoal base e5 e16 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v14])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e22, e18, e15, e17, e19]) (by decide)

theorem p5_17 : pGoal base e5 e17 :=
  pIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v15])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e15]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
