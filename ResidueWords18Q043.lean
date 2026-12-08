import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q6_10 : qGoal base v6 e10 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v1, v2])
    (q:=[e3, e6, e4, e7, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24, e0, e1]) (by decide)

theorem q6_11 : qGoal base v6 e11 :=
  qIndexed_sound base (p:=[v6, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3])
    (q:=[e5, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2]) (by decide)

theorem q6_12 : qGoal base v6 e12 :=
  qIndexed_sound base (p:=[v6, v4, v7, v2, v1, v0, v5, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9])
    (q:=[e3, e6, e10, e1, e0, e8, e7, e11, e25, e14, e13, e21, e15, e18, e16, e20]) (by decide)

theorem q6_13 : qGoal base v6 e13 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v14, v16, v11, v12, v17, v15, v10])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e20, e16, e22, e14, e23, e17, e21]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
