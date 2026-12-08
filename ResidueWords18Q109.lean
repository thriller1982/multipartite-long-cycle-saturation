import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q16_4 : qGoal base v16 e4 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v7, v2, v1, v0, v9, v10, v11, v12, v3, v8, v5])
    (q:=[e16, e19, e17, e15, e26, e6, e10, e1, e0, e24, e12, e13, e14, e25, e11, e7]) (by decide)

theorem q16_5 : qGoal base v16 e5 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v7, v5, v8, v3, v12, v11, v10, v9, v0, v1, v6])
    (q:=[e16, e19, e17, e15, e26, e6, e4, e7, e11, e25, e14, e13, e12, e24, e0, e9]) (by decide)

theorem q16_6 : qGoal base v16 e6 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v8, v5, v0, v9, v10, v11, v12, v3, v2, v7])
    (q:=[e16, e19, e17, e15, e26, e3, e5, e7, e8, e24, e12, e13, e14, e25, e2, e10]) (by decide)

theorem q16_7 : qGoal base v16 e7 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v13, v4, v6, v1, v2, v7, v5, v0, v9, v10, v11, v12, v3, v8])
    (q:=[e16, e19, e17, e15, e26, e3, e9, e1, e10, e4, e8, e24, e12, e13, e14, e25, e11]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
