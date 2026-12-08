import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q4_8 : qGoal base v4 e8 :=
  qIndexed_sound base (p:=[v4, v6, v1, v2, v7, v5, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0])
    (q:=[e3, e9, e1, e10, e4, e7, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24]) (by decide)

theorem q4_9 : qGoal base v4 e9 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v7, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v1])
    (q:=[e3, e5, e7, e4, e10, e2, e25, e14, e13, e21, e15, e18, e16, e20, e24, e0]) (by decide)

theorem q4_10 : qGoal base v4 e10 :=
  qIndexed_sound base (p:=[v4, v7, v5, v8, v6, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2])
    (q:=[e6, e4, e7, e5, e9, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e2]) (by decide)

theorem q4_11 : qGoal base v4 e11 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3])
    (q:=[e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
