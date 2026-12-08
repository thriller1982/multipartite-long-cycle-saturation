import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q13_1 : qGoal base v13 e1 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v16, v11, v10, v9, v0, v5, v8, v3, v2, v7, v4, v6, v1])
    (q:=[e15, e17, e19, e16, e22, e13, e12, e24, e8, e7, e11, e2, e10, e6, e3, e9]) (by decide)

theorem q13_2 : qGoal base v13 e2 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e15, e17, e19, e20, e12, e13, e14, e25, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q13_3 : qGoal base v13 e3 :=
  qIndexed_sound base (p:=[v13, v4, v7, v5, v8, v3, v12, v11, v16, v14, v17, v15, v10, v9, v0, v1, v6])
    (q:=[e26, e6, e4, e7, e11, e25, e14, e22, e16, e19, e17, e21, e12, e24, e0, e9]) (by decide)

theorem q13_4 : qGoal base v13 e4 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v6, v4, v7, v2, v3, v8, v5])
    (q:=[e15, e17, e19, e16, e22, e13, e12, e24, e0, e9, e3, e6, e10, e2, e11, e7]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
