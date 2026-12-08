import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q16_16 : qGoal base v16 e16 :=
  qIndexed_sound base (p:=[v16, v13, v15, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v14])
    (q:=[e18, e15, e21, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23, e19]) (by decide)

theorem q16_17 : qGoal base v16 e17 :=
  qIndexed_sound base (p:=[v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15])
    (q:=[e16, e19, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15]) (by decide)

theorem q16_18 : qGoal base v16 e18 :=
  qIndexed_sound base (p:=[v16, v14, v17, v15, v10, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13])
    (q:=[e16, e19, e17, e21, e13, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26]) (by decide)

theorem q16_19 : qGoal base v16 e19 :=
  qIndexed_sound base (p:=[v16, v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v15, v17])
    (q:=[e16, e20, e12, e13, e14, e25, e2, e1, e0, e8, e7, e5, e3, e26, e15, e17]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
