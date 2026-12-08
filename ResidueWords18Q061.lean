import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q9_1 : qGoal base v9 e1 :=
  qIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q9_2 : qGoal base v9 e2 :=
  qIndexed_sound base (p:=[v9, v10, v11, v16, v13, v15, v17, v12, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e12, e13, e22, e18, e15, e17, e23, e25, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q9_3 : qGoal base v9 e3 :=
  qIndexed_sound base (p:=[v9, v0, v1, v2, v7, v5, v8, v3, v12, v11, v10, v15, v17, v14, v16, v13, v4])
    (q:=[e24, e0, e1, e10, e4, e7, e11, e25, e14, e13, e21, e17, e19, e16, e18, e26]) (by decide)

theorem q9_4 : qGoal base v9 e4 :=
  qIndexed_sound base (p:=[v9, v10, v11, v12, v17, v14, v16, v13, v4, v7, v2, v3, v8, v6, v1, v0, v5])
    (q:=[e12, e13, e14, e23, e19, e16, e18, e26, e6, e10, e2, e11, e5, e9, e0, e8]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
