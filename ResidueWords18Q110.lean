import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q16_8 : qGoal base v16 e8 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3, v12, v11, v10, v9, v0])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e2, e25, e14, e13, e12, e24]) (by decide)

theorem q16_9 : qGoal base v16 e9 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3, v12, v11, v10, v9, v0, v1])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e2, e25, e14, e13, e12, e24, e0]) (by decide)

theorem q16_10 : qGoal base v16 e10 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v7, v5, v8, v6, v1, v0, v9, v10, v11, v12, v3, v2])
    (q:=[e16, e19, e17, e15, e26, e6, e4, e7, e5, e9, e0, e24, e12, e13, e14, e25, e2]) (by decide)

theorem q16_11 : qGoal base v16 e11 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12, v3])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e14, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
