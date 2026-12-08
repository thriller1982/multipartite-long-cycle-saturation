import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q13_17 : qGoal base v13 e17 :=
  qIndexed_sound base (p:=[v13, v15, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v11, v16, v14, v17])
    (q:=[e15, e21, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e14, e22, e16, e19]) (by decide)

theorem q13_18 : qGoal base v13 e18 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v11, v16])
    (q:=[e15, e17, e19, e20, e24, e0, e1, e10, e6, e3, e5, e11, e25, e14, e22]) (by decide)

theorem q13_19 : qGoal base v13 e19 :=
  qIndexed_sound base (p:=[v13, v15, v10, v11, v16, v14, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17])
    (q:=[e15, e21, e13, e22, e16, e20, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23]) (by decide)

theorem q13_20 : qGoal base v13 e20 :=
  qIndexed_sound base (p:=[v13, v15, v10, v11, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9])
    (q:=[e15, e21, e13, e22, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
