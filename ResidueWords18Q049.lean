import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q7_7 : qGoal base v7 e7 :=
  qIndexed_sound base (p:=[v7, v5, v0, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8])
    (q:=[e4, e8, e0, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3, e5]) (by decide)

theorem q7_8 : qGoal base v7 e8 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1, v0])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1, e0]) (by decide)

theorem q7_9 : qGoal base v7 e9 :=
  qIndexed_sound base (p:=[v7, v5, v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v3, v2, v1])
    (q:=[e4, e8, e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e5, e11, e2, e1]) (by decide)

theorem q7_10 : qGoal base v7 e10 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
