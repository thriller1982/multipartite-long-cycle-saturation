import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q6_26 : qGoal base v6 e26 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18]) (by decide)

theorem q7_0 : qGoal base v7 e0 :=
  qIndexed_sound base (p:=[v7, v5, v8, v3, v2, v1, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0])
    (q:=[e4, e7, e11, e2, e1, e9, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24]) (by decide)

theorem q7_1 : qGoal base v7 e1 :=
  qIndexed_sound base (p:=[v7, v2, v3, v8, v5, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v1])
    (q:=[e10, e2, e11, e7, e8, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e9]) (by decide)

theorem q7_2 : qGoal base v7 e2 :=
  qIndexed_sound base (p:=[v7, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3])
    (q:=[e10, e1, e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
