import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q4_16 : qGoal base v4 e16 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v15, v13, v16, v11, v12, v17, v14])
    (q:=[e3, e5, e7, e4, e10, e1, e0, e24, e12, e21, e15, e18, e22, e14, e23, e19]) (by decide)

theorem q4_17 : qGoal base v4 e17 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v15])
    (q:=[e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e15]) (by decide)

theorem q4_18 : qGoal base v4 e18 :=
  qIndexed_sound base (p:=[v4, v13, v15, v17, v14, v9, v0, v1, v6, v8, v5, v7, v2, v3, v12, v11, v16])
    (q:=[e26, e15, e17, e19, e20, e24, e0, e9, e5, e7, e4, e10, e2, e25, e14, e22]) (by decide)

theorem q4_19 : qGoal base v4 e19 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v7, v2, v1, v0, v9, v14, v16, v13, v15, v10, v11, v12, v17])
    (q:=[e3, e5, e7, e4, e10, e1, e0, e24, e20, e16, e18, e15, e21, e13, e14, e23]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
