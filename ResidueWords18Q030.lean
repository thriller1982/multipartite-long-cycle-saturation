import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q4_12 : qGoal base v4 e12 :=
  qIndexed_sound base (p:=[v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v7, v5, v8, v6, v1, v0, v9])
    (q:=[e26, e15, e17, e19, e16, e22, e14, e25, e2, e10, e4, e7, e5, e9, e0, e24]) (by decide)

theorem q4_13 : qGoal base v4 e13 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v7, v2, v1, v0, v9, v14, v17, v12, v11, v16, v13, v15, v10])
    (q:=[e3, e5, e7, e4, e10, e1, e0, e24, e20, e19, e23, e14, e22, e18, e15, e21]) (by decide)

theorem q4_14 : qGoal base v4 e14 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e3, e5, e7, e8, e0, e1, e2, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q4_15 : qGoal base v4 e15 :=
  qIndexed_sound base (p:=[v4, v13, v16, v14, v17, v12, v3, v2, v7, v5, v8, v6, v1, v0, v9, v10, v15])
    (q:=[e26, e18, e16, e19, e23, e25, e2, e10, e4, e7, e5, e9, e0, e24, e12, e21]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
