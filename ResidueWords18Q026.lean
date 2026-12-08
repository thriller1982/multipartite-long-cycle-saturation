import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q3_23 : qGoal base v3 e23 :=
  qIndexed_sound base (p:=[v3, v12, v11, v10, v9, v0, v1, v2, v7, v5, v8, v6, v4, v13, v16, v14, v17])
    (q:=[e25, e14, e13, e12, e24, e0, e1, e10, e4, e7, e5, e3, e26, e18, e16, e19]) (by decide)

theorem q3_24 : qGoal base v3 e24 :=
  qIndexed_sound base (p:=[v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e25, e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0]) (by decide)

theorem q3_25 : qGoal base v3 e25 :=
  qIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14]) (by decide)

theorem q3_26 : qGoal base v3 e26 :=
  qIndexed_sound base (p:=[v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v1, v2, v7, v5, v8, v6, v4])
    (q:=[e25, e14, e13, e21, e15, e18, e16, e20, e24, e0, e1, e10, e4, e7, e5, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
