import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q14_22 : qGoal base v14 e22 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10, v11])
    (q:=[e16, e18, e15, e17, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e12, e13]) (by decide)

theorem q14_23 : qGoal base v14 e23 :=
  qIndexed_sound base (p:=[v14, v17, v15, v13, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12])
    (q:=[e19, e17, e15, e18, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25]) (by decide)

theorem q14_24 : qGoal base v14 e24 :=
  qIndexed_sound base (p:=[v14, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e20, e12, e13, e22, e18, e15, e17, e23, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

theorem q14_25 : qGoal base v14 e25 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3])
    (q:=[e16, e18, e15, e17, e23, e14, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
