import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q16_24 : qGoal base v16 e24 :=
  qIndexed_sound base (p:=[v16, v14, v9, v10, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e16, e20, e12, e13, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0]) (by decide)

theorem q16_25 : qGoal base v16 e25 :=
  qIndexed_sound base (p:=[v16, v14, v9, v10, v11, v12, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e16, e20, e12, e13, e14, e23, e17, e15, e26, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem q16_26 : qGoal base v16 e26 :=
  qIndexed_sound base (p:=[v16, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e18, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem q17_0 : qGoal base v17 e0 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
