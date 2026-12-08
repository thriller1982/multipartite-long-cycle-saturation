import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q2_2 : qGoal base v2 e2 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3])
    (q:=[e1, e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25]) (by decide)

theorem q2_3 : qGoal base v2 e3 :=
  qIndexed_sound base (p:=[v2, v1, v6, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v5, v7, v4])
    (q:=[e1, e9, e5, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24, e8, e4, e6]) (by decide)

theorem q2_4 : qGoal base v2 e4 :=
  qIndexed_sound base (p:=[v2, v7, v4, v6, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8, v5])
    (q:=[e10, e6, e3, e9, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11, e7]) (by decide)

theorem q2_5 : qGoal base v2 e5 :=
  qIndexed_sound base (p:=[v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8, v5, v7, v4, v6])
    (q:=[e1, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11, e7, e4, e6, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
