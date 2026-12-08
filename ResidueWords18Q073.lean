import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q10_22 : qGoal base v10 e22 :=
  qIndexed_sound base (p:=[v10, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v14, v16])
    (q:=[e13, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e20, e16]) (by decide)

theorem q10_23 : qGoal base v10 e23 :=
  qIndexed_sound base (p:=[v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v12])
    (q:=[e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16, e22, e14]) (by decide)

theorem q10_24 : qGoal base v10 e24 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e12, e20, e16, e22, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0]) (by decide)

theorem q10_25 : qGoal base v10 e25 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e12, e20, e16, e22, e14, e23, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
