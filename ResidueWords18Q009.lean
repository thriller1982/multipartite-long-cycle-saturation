import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q1_9 : qGoal base v1 e9 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v8, v6])
    (q:=[e0, e8, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e11, e5]) (by decide)

theorem q1_10 : qGoal base v1 e10 :=
  qIndexed_sound base (p:=[v1, v2, v3, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v5, v7])
    (q:=[e1, e2, e11, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e8, e4]) (by decide)

theorem q1_11 : qGoal base v1 e11 :=
  qIndexed_sound base (p:=[v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v3])
    (q:=[e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4, e10, e2]) (by decide)

theorem q1_12 : qGoal base v1 e12 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v8, v6, v4, v13, v15, v17, v12, v11, v16, v14, v9])
    (q:=[e0, e8, e4, e10, e2, e11, e5, e3, e26, e15, e17, e23, e14, e22, e16, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
