import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q13_21 : qGoal base v13 e21 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10])
    (q:=[e15, e17, e19, e16, e22, e14, e25, e2, e1, e9, e3, e6, e4, e8, e24, e12]) (by decide)

theorem q13_22 : qGoal base v13 e22 :=
  qIndexed_sound base (p:=[v13, v16, v14, v17, v15, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v11])
    (q:=[e18, e16, e19, e17, e21, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e14]) (by decide)

theorem q13_23 : qGoal base v13 e23 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12])
    (q:=[e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25]) (by decide)

theorem q13_24 : qGoal base v13 e24 :=
  qIndexed_sound base (p:=[v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
