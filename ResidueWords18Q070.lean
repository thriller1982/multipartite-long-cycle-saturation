import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q10_10 : qGoal base v10 e10 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v13, v15, v17, v12, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e12, e20, e16, e18, e15, e17, e23, e25, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q10_11 : qGoal base v10 e11 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e12, e20, e16, e22, e14, e23, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem q10_12 : qGoal base v10 e12 :=
  qIndexed_sound base (p:=[v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9])
    (q:=[e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4, e10, e1, e0, e24]) (by decide)

theorem q10_13 : qGoal base v10 e13 :=
  qIndexed_sound base (p:=[v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11])
    (q:=[e12, e20, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
