import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q10_14 : qGoal base v10 e14 :=
  qIndexed_sound base (p:=[v10, v11, v16, v14, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v12])
    (q:=[e13, e22, e16, e20, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e23]) (by decide)

theorem q10_15 : qGoal base v10 e15 :=
  qIndexed_sound base (p:=[v10, v15, v17, v14, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v11, v16, v13])
    (q:=[e21, e17, e19, e20, e24, e0, e1, e10, e6, e3, e5, e11, e25, e14, e22, e18]) (by decide)

theorem q10_16 : qGoal base v10 e16 :=
  qIndexed_sound base (p:=[v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v17, v14])
    (q:=[e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e14, e22, e18, e15, e17, e19]) (by decide)

theorem q10_17 : qGoal base v10 e17 :=
  qIndexed_sound base (p:=[v10, v15, v13, v16, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v14, v17])
    (q:=[e21, e15, e18, e22, e14, e25, e2, e1, e9, e3, e6, e4, e8, e24, e20, e19]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
