import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q17_25 : qGoal base v17 e25 :=
  qIndexed_sound base (p:=[v17, v12, v11, v10, v15, v13, v16, v14, v9, v0, v1, v2, v7, v4, v6, v8, v3])
    (q:=[e23, e14, e13, e21, e15, e18, e16, e20, e24, e0, e1, e10, e6, e3, e5, e11]) (by decide)

theorem q17_26 : qGoal base v17 e26 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e1, e0, e8, e7, e5, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
