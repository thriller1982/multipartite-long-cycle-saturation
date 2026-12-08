import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q5_9 : qGoal base v5 e9 :=
  qIndexed_sound base (p:=[v5, v7, v2, v3, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1])
    (q:=[e4, e10, e2, e11, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0]) (by decide)

theorem q5_10 : qGoal base v5 e10 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v1, v2])
    (q:=[e4, e6, e3, e5, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24, e0, e1]) (by decide)

theorem q5_11 : qGoal base v5 e11 :=
  qIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3])
    (q:=[e7, e5, e3, e6, e10, e1, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25]) (by decide)

theorem q5_12 : qGoal base v5 e12 :=
  qIndexed_sound base (p:=[v5, v7, v4, v13, v15, v10, v11, v16, v14, v17, v12, v3, v8, v6, v1, v0, v9])
    (q:=[e4, e6, e26, e15, e21, e13, e22, e16, e19, e23, e25, e11, e5, e9, e0, e24]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
