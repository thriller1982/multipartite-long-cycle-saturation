import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q13_25 : qGoal base v13 e25 :=
  qIndexed_sound base (p:=[v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v15, v17, v14, v16, v11, v12])
    (q:=[e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e21, e17, e19, e16, e22, e14]) (by decide)

theorem q13_26 : qGoal base v13 e26 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4])
    (q:=[e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6]) (by decide)

theorem q14_0 : qGoal base v14 e0 :=
  qIndexed_sound base (p:=[v14, v16, v13, v4, v6, v1, v2, v7, v5, v8, v3, v12, v17, v15, v10, v9, v0])
    (q:=[e16, e18, e26, e3, e9, e1, e10, e4, e7, e11, e25, e23, e17, e21, e12, e24]) (by decide)

theorem q14_1 : qGoal base v14 e1 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v11, v10, v9, v0, v5, v7, v2, v3, v8, v6, v1])
    (q:=[e16, e18, e15, e17, e23, e14, e13, e12, e24, e8, e4, e10, e2, e11, e5, e9]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
