import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q9_25 : qGoal base v9 e25 :=
  qIndexed_sound base (p:=[v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v10, v11, v16, v14, v17, v12])
    (q:=[e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e21, e13, e22, e16, e19, e23]) (by decide)

theorem q9_26 : qGoal base v9 e26 :=
  qIndexed_sound base (p:=[v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v11, v10, v15, v17, v14, v16, v13])
    (q:=[e24, e0, e1, e10, e6, e3, e5, e11, e25, e14, e13, e21, e17, e19, e16, e18]) (by decide)

theorem q10_0 : qGoal base v10 e0 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v17, v15, v13, v4, v6, v8, v3, v2, v7, v5, v0])
    (q:=[e12, e20, e16, e22, e14, e23, e17, e15, e26, e3, e5, e11, e2, e10, e4, e8]) (by decide)

theorem q10_1 : qGoal base v10 e1 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v7, v4, v6, v8, v5, v0, v1])
    (q:=[e12, e20, e16, e18, e15, e17, e23, e25, e2, e10, e6, e3, e5, e7, e8, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
