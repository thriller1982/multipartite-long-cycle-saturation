import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q1_25 : qGoal base v1 e25 :=
  qIndexed_sound base (p:=[v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v3])
    (q:=[e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4, e10, e2]) (by decide)

theorem q1_26 : qGoal base v1 e26 :=
  qIndexed_sound base (p:=[v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v7, v5, v8, v6, v4])
    (q:=[e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e2, e10, e4, e7, e5, e3]) (by decide)

theorem q2_0 : qGoal base v2 e0 :=
  qIndexed_sound base (p:=[v2, v1, v6, v4, v7, v5, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0])
    (q:=[e1, e9, e3, e6, e4, e7, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24]) (by decide)

theorem q2_1 : qGoal base v2 e1 :=
  qIndexed_sound base (p:=[v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1])
    (q:=[e2, e11, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
