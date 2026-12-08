import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q9_5 : qGoal base v9 e5 :=
  qIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v7, v2, v3, v8, v5, v0, v1, v6])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e6, e10, e2, e11, e7, e8, e0, e9]) (by decide)

theorem q9_6 : qGoal base v9 e6 :=
  qIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v3, v2, v1, v0, v5, v7])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e11, e2, e1, e0, e8, e4]) (by decide)

theorem q9_7 : qGoal base v9 e7 :=
  qIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v1, v0, v5, v7, v2, v3, v8])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e3, e9, e0, e8, e4, e10, e2, e11]) (by decide)

theorem q9_8 : qGoal base v9 e8 :=
  qIndexed_sound base (p:=[v9, v0, v1, v2, v3, v12, v11, v10, v15, v17, v14, v16, v13, v4, v6, v8, v5])
    (q:=[e24, e0, e1, e2, e25, e14, e13, e21, e17, e19, e16, e18, e26, e3, e5, e7]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
