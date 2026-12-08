import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q5_25 : qGoal base v5 e25 :=
  qIndexed_sound base (p:=[v5, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v3])
    (q:=[e4, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e11]) (by decide)

theorem q5_26 : qGoal base v5 e26 :=
  qIndexed_sound base (p:=[v5, v7, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8, v6, v4])
    (q:=[e4, e10, e1, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11, e5, e3]) (by decide)

theorem q6_0 : qGoal base v6 e0 :=
  qIndexed_sound base (p:=[v6, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0])
    (q:=[e9, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24]) (by decide)

theorem q6_1 : qGoal base v6 e1 :=
  qIndexed_sound base (p:=[v6, v1, v0, v5, v8, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v2])
    (q:=[e9, e0, e8, e7, e11, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6, e10]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
