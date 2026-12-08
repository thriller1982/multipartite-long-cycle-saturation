import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q5_17 : qGoal base v5 e17 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v15])
    (q:=[e4, e6, e3, e5, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e15]) (by decide)

theorem q5_18 : qGoal base v5 e18 :=
  qIndexed_sound base (p:=[v5, v7, v2, v1, v0, v9, v10, v11, v12, v3, v8, v6, v4, v13, v15, v17, v14, v16])
    (q:=[e4, e10, e1, e0, e24, e12, e13, e14, e25, e11, e5, e3, e26, e15, e17, e19, e16]) (by decide)

theorem q5_19 : qGoal base v5 e19 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v2, v1, v0, v9, v10, v15, v13, v16, v11, v12, v17])
    (q:=[e4, e6, e3, e5, e11, e2, e1, e0, e24, e12, e21, e15, e18, e22, e14, e23]) (by decide)

theorem q5_20 : qGoal base v5 e20 :=
  qIndexed_sound base (p:=[v5, v7, v4, v13, v15, v10, v11, v16, v14, v17, v12, v3, v8, v6, v1, v0, v9])
    (q:=[e4, e6, e26, e15, e21, e13, e22, e16, e19, e23, e25, e11, e5, e9, e0, e24]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
