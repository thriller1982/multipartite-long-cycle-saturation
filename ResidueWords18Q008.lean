import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q1_5 : qGoal base v1 e5 :=
  qIndexed_sound base (p:=[v1, v6, v4, v7, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v5, v8])
    (q:=[e9, e3, e6, e10, e2, e25, e14, e13, e21, e15, e18, e16, e20, e24, e8, e7]) (by decide)

theorem q1_6 : qGoal base v1 e6 :=
  qIndexed_sound base (p:=[v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v7])
    (q:=[e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e10]) (by decide)

theorem q1_7 : qGoal base v1 e7 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8])
    (q:=[e0, e8, e4, e10, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3, e5]) (by decide)

theorem q1_8 : qGoal base v1 e8 :=
  qIndexed_sound base (p:=[v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v3, v2, v7, v5])
    (q:=[e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e11, e2, e10, e4]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
