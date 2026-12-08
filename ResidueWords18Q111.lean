import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q16_12 : qGoal base v16 e12 :=
  qIndexed_sound base (p:=[v16, v14, v17, v12, v11, v10, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9])
    (q:=[e16, e19, e23, e14, e13, e21, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24]) (by decide)

theorem q16_13 : qGoal base v16 e13 :=
  qIndexed_sound base (p:=[v16, v11, v12, v17, v14, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v10])
    (q:=[e22, e14, e23, e19, e20, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e21]) (by decide)

theorem q16_14 : qGoal base v16 e14 :=
  qIndexed_sound base (p:=[v16, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12])
    (q:=[e22, e13, e12, e20, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25]) (by decide)

theorem q16_15 : qGoal base v16 e15 :=
  qIndexed_sound base (p:=[v16, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v14, v17, v12, v11, v10, v15])
    (q:=[e18, e26, e3, e5, e7, e4, e10, e1, e0, e24, e20, e19, e23, e14, e13, e21]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
