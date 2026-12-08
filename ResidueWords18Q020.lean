import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q2_26 : qGoal base v2 e26 :=
  qIndexed_sound base (p:=[v2, v1, v6, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v5, v7, v4])
    (q:=[e1, e9, e5, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24, e8, e4, e6]) (by decide)

theorem q3_0 : qGoal base v3 e0 :=
  qIndexed_sound base (p:=[v3, v2, v1, v6, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0])
    (q:=[e2, e1, e9, e5, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24]) (by decide)

theorem q3_1 : qGoal base v3 e1 :=
  qIndexed_sound base (p:=[v3, v2, v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1])
    (q:=[e2, e10, e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0]) (by decide)

theorem q3_2 : qGoal base v3 e2 :=
  qIndexed_sound base (p:=[v3, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v5, v7, v2])
    (q:=[e11, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e8, e4, e10]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
