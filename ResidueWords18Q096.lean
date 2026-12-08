import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q14_6 : qGoal base v14 e6 :=
  qIndexed_sound base (p:=[v14, v16, v11, v10, v9, v0, v1, v2, v3, v12, v17, v15, v13, v4, v6, v8, v5, v7])
    (q:=[e16, e22, e13, e12, e24, e0, e1, e2, e25, e23, e17, e15, e26, e3, e5, e7, e4]) (by decide)

theorem q14_7 : qGoal base v14 e7 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v11, v10, v9, v0, v1, v6, v4, v7, v2, v3, v8])
    (q:=[e16, e18, e15, e17, e23, e14, e13, e12, e24, e0, e9, e3, e6, e10, e2, e11]) (by decide)

theorem q14_8 : qGoal base v14 e8 :=
  qIndexed_sound base (p:=[v14, v16, v13, v4, v6, v1, v2, v7, v5, v8, v3, v12, v17, v15, v10, v9, v0])
    (q:=[e16, e18, e26, e3, e9, e1, e10, e4, e7, e11, e25, e23, e17, e21, e12, e24]) (by decide)

theorem q14_9 : qGoal base v14 e9 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v11, v10, v9, v0, v5, v7, v4, v6, v8, v3, v2, v1])
    (q:=[e16, e18, e15, e17, e23, e14, e13, e12, e24, e8, e4, e6, e3, e5, e11, e2, e1]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
