import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q6_22 : qGoal base v6 e22 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v15, v13, v16, v14, v17, v12, v11])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e21, e15, e18, e16, e19, e23, e14]) (by decide)

theorem q6_23 : qGoal base v6 e23 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v15, v17, v14, v16, v11, v12])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e21, e17, e19, e16, e22, e14]) (by decide)

theorem q6_24 : qGoal base v6 e24 :=
  qIndexed_sound base (p:=[v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v5, v7, v2, v1, v0])
    (q:=[e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e7, e4, e10, e1, e0]) (by decide)

theorem q6_25 : qGoal base v6 e25 :=
  qIndexed_sound base (p:=[v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v7, v5, v8, v3])
    (q:=[e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e10, e4, e7, e11]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
