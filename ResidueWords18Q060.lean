import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q8_24 : qGoal base v8 e24 :=
  qIndexed_sound base (p:=[v8, v6, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v5, v0])
    (q:=[e5, e9, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6, e4, e8]) (by decide)

theorem q8_25 : qGoal base v8 e25 :=
  qIndexed_sound base (p:=[v8, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10, v11, v16, v13, v15, v17, v12])
    (q:=[e11, e2, e1, e9, e3, e6, e4, e8, e24, e12, e13, e22, e18, e15, e17, e23]) (by decide)

theorem q8_26 : qGoal base v8 e26 :=
  qIndexed_sound base (p:=[v8, v6, v1, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v5, v7, v4])
    (q:=[e5, e9, e1, e2, e25, e14, e13, e21, e15, e18, e16, e20, e24, e8, e4, e6]) (by decide)

theorem q9_0 : qGoal base v9 e0 :=
  qIndexed_sound base (p:=[v9, v0, v5, v7, v4, v13, v15, v10, v11, v16, v14, v17, v12, v3, v8, v6, v1])
    (q:=[e24, e8, e4, e6, e26, e15, e21, e13, e22, e16, e19, e23, e25, e11, e5, e9]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
