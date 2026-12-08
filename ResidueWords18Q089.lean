import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q13_5 : qGoal base v13 e5 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v6])
    (q:=[e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e3]) (by decide)

theorem q13_6 : qGoal base v13 e6 :=
  qIndexed_sound base (p:=[v13, v4, v6, v8, v5, v0, v9, v10, v15, v17, v14, v16, v11, v12, v3, v2, v7])
    (q:=[e26, e3, e5, e7, e8, e24, e12, e21, e17, e19, e16, e22, e14, e25, e2, e10]) (by decide)

theorem q13_7 : qGoal base v13 e7 :=
  qIndexed_sound base (p:=[v13, v15, v17, v14, v16, v11, v10, v9, v0, v5, v7, v4, v6, v1, v2, v3, v8])
    (q:=[e15, e17, e19, e16, e22, e13, e12, e24, e8, e4, e6, e3, e9, e1, e2, e11]) (by decide)

theorem q13_8 : qGoal base v13 e8 :=
  qIndexed_sound base (p:=[v13, v4, v6, v8, v5, v7, v2, v3, v12, v11, v16, v14, v17, v15, v10, v9, v0])
    (q:=[e26, e3, e5, e7, e4, e10, e2, e25, e14, e22, e16, e19, e17, e21, e12, e24]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
