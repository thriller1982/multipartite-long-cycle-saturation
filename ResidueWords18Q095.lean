import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q14_2 : qGoal base v14 e2 :=
  qIndexed_sound base (p:=[v14, v16, v13, v4, v6, v1, v0, v9, v10, v15, v17, v12, v3, v8, v5, v7, v2])
    (q:=[e16, e18, e26, e3, e9, e0, e24, e12, e21, e17, e23, e25, e11, e7, e4, e10]) (by decide)

theorem q14_3 : qGoal base v14 e3 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4])
    (q:=[e16, e18, e15, e17, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6]) (by decide)

theorem q14_4 : qGoal base v14 e4 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v5])
    (q:=[e16, e18, e15, e17, e23, e14, e13, e12, e24, e0, e1, e10, e6, e3, e5, e7]) (by decide)

theorem q14_5 : qGoal base v14 e5 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v6])
    (q:=[e16, e18, e15, e17, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
