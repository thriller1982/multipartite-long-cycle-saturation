import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q7_15 : qGoal base v7 e15 :=
  qIndexed_sound base (p:=[v7, v5, v8, v3, v12, v11, v16, v14, v17, v15, v10, v9, v0, v1, v6, v4, v13])
    (q:=[e4, e7, e11, e25, e14, e22, e16, e19, e17, e21, e12, e24, e0, e9, e3, e26]) (by decide)

theorem q7_16 : qGoal base v7 e16 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v16, v11, v10, v9, v0, v1, v2, v3, v12, v17, v14])
    (q:=[e4, e7, e5, e3, e26, e18, e22, e13, e12, e24, e0, e1, e2, e25, e23, e19]) (by decide)

theorem q7_17 : qGoal base v7 e17 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v16, v14, v17, v12, v3, v2, v1, v0, v9, v10, v15])
    (q:=[e4, e7, e5, e3, e26, e18, e16, e19, e23, e25, e2, e1, e0, e24, e12, e21]) (by decide)

theorem q7_18 : qGoal base v7 e18 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v9, v0, v1, v2, v3, v12, v11, v16])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e20, e24, e0, e1, e2, e25, e14, e22]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
