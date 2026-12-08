import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q2_22 : qGoal base v2 e22 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q2_23 : qGoal base v2 e23 :=
  qIndexed_sound base (p:=[v2, v1, v0, v9, v10, v11, v16, v14, v17, v15, v13, v4, v7, v5, v8, v3, v12])
    (q:=[e1, e0, e24, e12, e13, e22, e16, e19, e17, e15, e26, e6, e4, e7, e11, e25]) (by decide)

theorem q2_24 : qGoal base v2 e24 :=
  qIndexed_sound base (p:=[v2, v1, v6, v8, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v5, v0])
    (q:=[e1, e9, e5, e11, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6, e4, e8]) (by decide)

theorem q2_25 : qGoal base v2 e25 :=
  qIndexed_sound base (p:=[v2, v3, v8, v6, v1, v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12])
    (q:=[e2, e11, e5, e9, e0, e8, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
