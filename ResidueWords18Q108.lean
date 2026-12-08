import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q16_0 : qGoal base v16 e0 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3, v12, v11, v10, v9, v0])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e2, e25, e14, e13, e12, e24]) (by decide)

theorem q16_1 : qGoal base v16 e1 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3, v12, v11, v10, v9, v0, v1])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e2, e25, e14, e13, e12, e24, e0]) (by decide)

theorem q16_2 : qGoal base v16 e2 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v3, v12, v11, v10, v9, v0, v5, v7, v2])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e11, e25, e14, e13, e12, e24, e8, e4, e10]) (by decide)

theorem q16_3 : qGoal base v16 e3 :=
  qIndexed_sound base (p:=[v16, v14, v17, v12, v3, v2, v7, v5, v8, v6, v1, v0, v9, v10, v15, v13, v4])
    (q:=[e16, e19, e23, e25, e2, e10, e4, e7, e5, e9, e0, e24, e12, e21, e15, e26]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
