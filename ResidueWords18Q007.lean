import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q1_1 : qGoal base v1 e1 :=
  qIndexed_sound base (p:=[v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2])
    (q:=[e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2]) (by decide)

theorem q1_2 : qGoal base v1 e2 :=
  qIndexed_sound base (p:=[v1, v2, v7, v5, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v3])
    (q:=[e1, e10, e4, e8, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e11]) (by decide)

theorem q1_3 : qGoal base v1 e3 :=
  qIndexed_sound base (p:=[v1, v6, v8, v5, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v7, v4])
    (q:=[e9, e5, e7, e8, e24, e12, e13, e22, e18, e15, e17, e23, e25, e2, e10, e6]) (by decide)

theorem q1_4 : qGoal base v1 e4 :=
  qIndexed_sound base (p:=[v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v7, v4, v6, v8, v5])
    (q:=[e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e2, e10, e6, e3, e5, e7]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
