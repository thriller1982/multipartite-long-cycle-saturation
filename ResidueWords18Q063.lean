import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q9_9 : qGoal base v9 e9 :=
  qIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q9_10 : qGoal base v9 e10 :=
  qIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v7, v5, v0, v1, v6, v8, v3, v2])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e6, e4, e8, e0, e9, e5, e11, e2]) (by decide)

theorem q9_11 : qGoal base v9 e11 :=
  qIndexed_sound base (p:=[v9, v0, v1, v2, v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3])
    (q:=[e24, e0, e1, e10, e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25]) (by decide)

theorem q9_12 : qGoal base v9 e12 :=
  qIndexed_sound base (p:=[v9, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v15, v10])
    (q:=[e20, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23, e17, e21]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
