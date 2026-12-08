import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q7_19 : qGoal base v7 e19 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v10, v11, v16, v14, v9, v0, v1, v2, v3, v12, v17])
    (q:=[e4, e7, e5, e3, e26, e15, e21, e13, e22, e16, e20, e24, e0, e1, e2, e25, e23]) (by decide)

theorem q7_20 : qGoal base v7 e20 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24]) (by decide)

theorem q7_21 : qGoal base v7 e21 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9, v10])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24, e12]) (by decide)

theorem q7_22 : qGoal base v7 e22 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v16, v14, v17, v15, v10, v9, v0, v1, v2, v3, v12, v11])
    (q:=[e4, e7, e5, e3, e26, e18, e16, e19, e17, e21, e12, e24, e0, e1, e2, e25, e14]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
