import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q3_3 : qGoal base v3 e3 :=
  qIndexed_sound base (p:=[v3, v2, v7, v5, v8, v6, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4])
    (q:=[e2, e10, e4, e7, e5, e9, e0, e24, e12, e13, e14, e23, e19, e16, e18, e26]) (by decide)

theorem q3_4 : qGoal base v3 e4 :=
  qIndexed_sound base (p:=[v3, v2, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v6, v8, v5])
    (q:=[e2, e10, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e9, e5, e7]) (by decide)

theorem q3_5 : qGoal base v3 e5 :=
  qIndexed_sound base (p:=[v3, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6])
    (q:=[e11, e7, e4, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3]) (by decide)

theorem q3_6 : qGoal base v3 e6 :=
  qIndexed_sound base (p:=[v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7])
    (q:=[e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
