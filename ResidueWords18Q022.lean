import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q3_7 : qGoal base v3 e7 :=
  qIndexed_sound base (p:=[v3, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v7, v5])
    (q:=[e11, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e10, e4]) (by decide)

theorem q3_8 : qGoal base v3 e8 :=
  qIndexed_sound base (p:=[v3, v2, v1, v6, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0])
    (q:=[e2, e1, e9, e5, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24]) (by decide)

theorem q3_9 : qGoal base v3 e9 :=
  qIndexed_sound base (p:=[v3, v2, v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1])
    (q:=[e2, e10, e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0]) (by decide)

theorem q3_10 : qGoal base v3 e10 :=
  qIndexed_sound base (p:=[v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7])
    (q:=[e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
