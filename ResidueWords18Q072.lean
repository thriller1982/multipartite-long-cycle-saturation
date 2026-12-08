import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q10_18 : qGoal base v10 e18 :=
  qIndexed_sound base (p:=[v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v16])
    (q:=[e12, e20, e19, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e22]) (by decide)

theorem q10_19 : qGoal base v10 e19 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17])
    (q:=[e12, e20, e16, e22, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26, e15, e17]) (by decide)

theorem q10_20 : qGoal base v10 e20 :=
  qIndexed_sound base (p:=[v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v12, v11, v16, v14])
    (q:=[e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e23, e14, e22, e16]) (by decide)

theorem q10_21 : qGoal base v10 e21 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v17, v15])
    (q:=[e12, e20, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2, e25, e23, e17]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
